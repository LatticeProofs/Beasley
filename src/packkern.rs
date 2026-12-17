//! Native polynomial-basis transpose for the binary Longfellow profile.
//! All positions and masks are fixed. The caller handles feature detection.
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

#[cfg(target_arch = "x86_64")]
pub(super) fn available() -> bool {
    std::is_x86_feature_detected!("avx512f")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("vpclmulqdq")
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw")]
pub(super) unsafe fn pack(bits: &[bool]) -> Vec<u128> {
    let mut out = Vec::with_capacity(bits.len().div_ceil(128));
    let mut chunks = bits.chunks_exact(128);
    for b in chunks.by_ref() {
        // SAFETY: Rust bool has byte representation 0 or 1. Each chunk
        // contains two complete 64-byte vectors, with no alignment assumed.
        let (lo, hi) = unsafe {
            (
                _mm512_loadu_si512(b.as_ptr().cast()),
                _mm512_loadu_si512(b.as_ptr().add(64).cast()),
            )
        };
        out.push(
            _mm512_test_epi8_mask(lo, lo) as u128 | ((_mm512_test_epi8_mask(hi, hi) as u128) << 64),
        );
    }
    if !chunks.remainder().is_empty() {
        out.push(
            chunks
                .remainder()
                .iter()
                .enumerate()
                .fold(0, |v, (i, &b)| v | ((b as u128) << i)),
        );
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
pub(super) unsafe fn transform(rows: &mut [u128; 128], scale: u128) {
    // SAFETY: same target features and complete row.
    unsafe {
        transform_inner::<true>(rows, scale);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
unsafe fn transform_inner<const SCALE: bool>(rows: &mut [u128; 128], scale: u128) {
    // Each vector stores four rows, low and high halves adjacent.
    // SAFETY: identical size and all patterns valid for both types.
    let mut x: [__m512i; 32] = unsafe { std::mem::transmute(*rows) };
    for i in 0..16 {
        let (a, b) = (x[i], x[i + 16]);
        x[i] = _mm512_unpacklo_epi64(a, b);
        x[i + 16] = _mm512_unpackhi_epi64(a, b);
    }
    macro_rules! step {
        ($n:literal) => {{
            let mask = _mm512_set1_epi64((u64::MAX / ((1u64 << $n) + 1)) as i64);
            for base in (0..32).step_by($n / 2) {
                for i in base..base + $n / 4 {
                    let j = i + $n / 4;
                    let t = _mm512_and_si512(
                        mask,
                        _mm512_xor_si512(_mm512_srli_epi64::<$n>(x[i]), x[j]),
                    );
                    x[i] = _mm512_xor_si512(x[i], _mm512_slli_epi64::<$n>(t));
                    x[j] = _mm512_xor_si512(x[j], t);
                }
            }
        }};
    }
    step!(32);
    step!(16);
    step!(8);
    step!(4);
    let den = _mm512_broadcast_i32x4(_mm_set_epi64x((scale >> 64) as i64, scale as i64));
    let poly = _mm512_set1_epi64(0x87);
    for v in &mut x {
        macro_rules! local {
            ($n:literal,$perm:literal,$high:literal) => {{
                let mask = _mm512_set1_epi64((u64::MAX / ((1u64 << $n) + 1)) as i64);
                let other = _mm512_shuffle_i64x2::<$perm>(*v, *v);
                let t =
                    _mm512_and_si512(mask, _mm512_xor_si512(_mm512_srli_epi64::<$n>(*v), other));
                let hi = _mm512_shuffle_i64x2::<$perm>(t, t);
                *v = _mm512_xor_si512(
                    *v,
                    _mm512_mask_blend_epi64($high, _mm512_slli_epi64::<$n>(t), hi),
                );
            }};
        }
        local!(2, 0x4e, 0xf0);
        local!(1, 0xb1, 0xcc);
        // Same numerator correction as Longfellow's binary128.rs.
        let hi = _mm512_bsrli_epi128::<8>(*v);
        let a = _mm512_xor_si512(
            _mm512_xor_si512(*v, _mm512_srli_epi64::<57>(hi)),
            _mm512_xor_si512(_mm512_srli_epi64::<62>(hi), _mm512_srli_epi64::<63>(hi)),
        );
        if !SCALE {
            *v = a;
            continue;
        }
        // Four independent polynomial products by the same scale.
        let low = _mm512_clmulepi64_epi128::<0>(a, den);
        let high = _mm512_clmulepi64_epi128::<17>(a, den);
        let mid = _mm512_xor_si512(
            _mm512_clmulepi64_epi128::<1>(a, den),
            _mm512_clmulepi64_epi128::<16>(a, den),
        );
        let mid = _mm512_xor_si512(
            mid,
            _mm512_xor_si512(
                _mm512_bslli_epi128::<8>(high),
                _mm512_clmulepi64_epi128::<1>(high, poly),
            ),
        );
        *v = _mm512_xor_si512(
            low,
            _mm512_xor_si512(
                _mm512_bslli_epi128::<8>(mid),
                _mm512_clmulepi64_epi128::<1>(mid, poly),
            ),
        );
    }
    // SAFETY: inverse of the representation conversion above.
    *rows = unsafe { std::mem::transmute(x) };
}

/// Apply the trace-dual numerators to a vector already scaled by dual[127].
/// Sum unreduced carryless products across the tile and reduce only once.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
pub(super) unsafe fn dot_numerators(rows: &mut [u128; 128], v: &[u128; 128]) -> u128 {
    // SAFETY: identical feature requirements, complete tile.
    unsafe { transform_inner::<false>(rows, 0) }
    let mut lo = _mm512_setzero_si512();
    let mut high = lo;
    let mut mid = lo;
    for i in (0..128).step_by(4) {
        // SAFETY: four readable entries in both arrays.
        let (a, b) = unsafe {
            (
                _mm512_loadu_si512(rows.as_ptr().add(i).cast()),
                _mm512_loadu_si512(v.as_ptr().add(i).cast()),
            )
        };
        lo = _mm512_xor_si512(lo, _mm512_clmulepi64_epi128::<0>(a, b));
        high = _mm512_xor_si512(high, _mm512_clmulepi64_epi128::<17>(a, b));
        mid = _mm512_xor_si512(
            mid,
            _mm512_xor_si512(
                _mm512_clmulepi64_epi128::<1>(a, b),
                _mm512_clmulepi64_epi128::<16>(a, b),
            ),
        );
    }
    let poly = _mm512_set1_epi64(0x87);
    mid = _mm512_xor_si512(
        mid,
        _mm512_xor_si512(
            _mm512_bslli_epi128::<8>(high),
            _mm512_clmulepi64_epi128::<1>(high, poly),
        ),
    );
    let out = _mm512_xor_si512(
        lo,
        _mm512_xor_si512(
            _mm512_bslli_epi128::<8>(mid),
            _mm512_clmulepi64_epi128::<1>(mid, poly),
        ),
    );
    // SAFETY: four full u128 lanes.
    let z: [u128; 4] = unsafe { std::mem::transmute(out) };
    z[0] ^ z[1] ^ z[2] ^ z[3]
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    use super::*;
    #[test]
    fn packing_matches_bit_definition() {
        if !available() {
            return;
        }
        let mut seed = 0x1234963319931336c7a9u128;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 27;
            seed
        };
        for len in [0, 1, 64, 127, 128, 129, 247, 4099] {
            let bits: Vec<_> = (0..len).map(|_| next() & 1 != 0).collect();
            let want: Vec<_> = bits
                .chunks(128)
                .map(|v| {
                    v.iter()
                        .enumerate()
                        .fold(0u128, |x, (i, &b)| x | ((b as u128) << i))
                })
                .collect();
            // SAFETY: feature guard above.
            assert_eq!(unsafe { pack(&bits) }, want);
        }
        for n in [0, 1, 2, 7, 8, 64, 96, 127, 128] {
            let mut raw = [0u128; 128];
            for i in 0..n {
                raw[127 - i] = next();
            }
            let d = next();
            let original = raw;
            // SAFETY: feature guard above.
            unsafe {
                transform(&mut raw, d);
            }
            let v = std::array::from_fn(|_| next());
            let scaled = v.map(|e| crate::mul(d, e));
            let expected = raw
                .iter()
                .zip(v)
                .fold(0u128, |acc, (&a, b)| acc ^ crate::mul(a, b));
            let mut data = original;
            // SAFETY: feature checks above.
            assert_eq!(unsafe { dot_numerators(&mut data, &scaled) }, expected);
            for i in 0..128 {
                let mut u = 0;
                for j in 0..128 {
                    u |= ((original[j] >> i) & 1) << j;
                }
                assert_eq!(
                    raw[i],
                    crate::mul(d, u ^ (u >> 121) ^ (u >> 126) ^ (u >> 127))
                );
            }
        }
    }
}
