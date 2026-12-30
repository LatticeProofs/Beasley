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

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
pub(super) use arm::{available, dot_numerators, pack, transform};

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod arm {
    use std::arch::aarch64::*;

    pub(crate) fn available() -> bool {
        std::arch::is_aarch64_feature_detected!("neon")
            && std::arch::is_aarch64_feature_detected!("aes")
            && std::arch::is_aarch64_feature_detected!("pmull")
    }

    /// Pack 128 Boolean bytes in eight vectors. Three pairwise-add stages
    /// combine groups of eight disjoint bit positions into a byte.
    ///
    /// # Safety
    /// The caller must first check that `available()` returns true.
    #[target_feature(enable = "neon,aes")]
    pub(crate) unsafe fn pack(bits: &[bool]) -> Vec<u128> {
        let weights = vreinterpretq_u8_u64(vdupq_n_u64(0x8040_2010_0804_0201));
        let mut out = Vec::with_capacity(bits.len().div_ceil(128));
        let mut chunks = bits.chunks_exact(128);
        for chunk in chunks.by_ref() {
            let mut pairs = [vdupq_n_u8(0); 4];
            for (pair, b) in pairs.iter_mut().zip(chunk.chunks_exact(32)) {
                // SAFETY: bool occupies one byte containing 0 or 1. Each
                // source holds 32 readable bytes. NEON permits unaligned loads.
                let (lo, hi) = unsafe {
                    (
                        vld1q_u8(b.as_ptr().cast()),
                        vld1q_u8(b.as_ptr().add(16).cast()),
                    )
                };
                *pair = vpaddq_u8(vmulq_u8(lo, weights), vmulq_u8(hi, weights));
            }
            let lo = vpaddq_u8(pairs[0], pairs[1]);
            let hi = vpaddq_u8(pairs[2], pairs[3]);
            out.push(vreinterpretq_p128_u8(vpaddq_u8(lo, hi)));
        }
        if !chunks.remainder().is_empty() {
            out.push(
                chunks
                    .remainder()
                    .iter()
                    .enumerate()
                    .fold(0, |word, (i, &b)| word | ((b as u128) << i)),
            );
        }
        out
    }

    /// Transpose the 128 by 128 bit matrix and correct the trace-dual
    /// numerators. Each vector holds a complete polynomial-basis row.
    #[target_feature(enable = "neon,aes")]
    fn numerators(rows: &mut [u128; 128]) {
        // Swap the matching row and column index bits from high to low.
        // TRN interleaves even or odd lanes for the four largest distances.
        macro_rules! lanes {
            ($n:literal, $cast:ident, $back:ident, $even:ident, $odd:ident) => {
                for group in rows.chunks_exact_mut(2 * $n) {
                    let (lo, hi) = group.split_at_mut($n);
                    for (a, b) in lo.iter_mut().zip(hi) {
                        let (u, v) = (
                            $cast(vreinterpretq_u64_p128(*a)),
                            $cast(vreinterpretq_u64_p128(*b)),
                        );
                        *a = vreinterpretq_p128_u64($back($even(u, v)));
                        *b = vreinterpretq_p128_u64($back($odd(u, v)));
                    }
                }
            };
        }
        let same = |v: uint64x2_t| v;
        lanes!(64, same, same, vtrn1q_u64, vtrn2q_u64);
        lanes!(
            32,
            vreinterpretq_u32_u64,
            vreinterpretq_u64_u32,
            vtrn1q_u32,
            vtrn2q_u32
        );
        lanes!(
            16,
            vreinterpretq_u16_u64,
            vreinterpretq_u64_u16,
            vtrn1q_u16,
            vtrn2q_u16
        );
        lanes!(
            8,
            vreinterpretq_u8_u64,
            vreinterpretq_u64_u8,
            vtrn1q_u8,
            vtrn2q_u8
        );
        macro_rules! bits {
            ($n:literal) => {{
                let mask = vdupq_n_u64(u64::MAX / ((1u64 << $n) + 1));
                for group in rows.chunks_exact_mut(2 * $n) {
                    let (lo, hi) = group.split_at_mut($n);
                    for (a, b) in lo.iter_mut().zip(hi) {
                        let (u, v) = (vreinterpretq_u64_p128(*a), vreinterpretq_u64_p128(*b));
                        let t = vandq_u64(mask, veorq_u64(vshrq_n_u64::<$n>(u), v));
                        *a = vreinterpretq_p128_u64(veorq_u64(u, vshlq_n_u64::<$n>(t)));
                        *b = vreinterpretq_p128_u64(veorq_u64(v, t));
                    }
                }
            }};
        }
        bits!(4);
        bits!(2);
        bits!(1);
        for v in rows {
            // Numerator = u + (u >> 121) + (u >> 126) + (u >> 127).
            let u = vreinterpretq_u64_p128(*v);
            let hi = vextq_u64::<1>(u, vdupq_n_u64(0));
            *v = vreinterpretq_p128_u64(veorq_u64(
                veorq_u64(u, vshrq_n_u64::<57>(hi)),
                veorq_u64(vshrq_n_u64::<62>(hi), vshrq_n_u64::<63>(hi)),
            ));
        }
    }

    // Karatsuba over GF(2)[X]. The middle product is kept in its unreduced
    // form so a whole dot product can share a single reduction.
    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn parts(a: u128, b: u128) -> [uint64x2_t; 3] {
        let (u, v) = (vreinterpretq_u64_p128(a), vreinterpretq_u64_p128(b));
        let ux = veorq_u64(u, vextq_u64::<1>(u, u));
        let vx = veorq_u64(v, vextq_u64::<1>(v, v));
        [
            vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(u), vgetq_lane_u64::<0>(v))),
            vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64::<0>(ux), vgetq_lane_u64::<0>(vx))),
            vreinterpretq_u64_p128(vmull_high_p64(
                vreinterpretq_p64_u64(u),
                vreinterpretq_p64_u64(v),
            )),
        ]
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn fold(v: uint64x2_t) -> uint64x2_t {
        let top = vmull_high_p64(
            vreinterpretq_p64_u64(v),
            vreinterpretq_p64_u64(vdupq_n_u64(0x87)),
        );
        veorq_u64(
            vextq_u64::<1>(vdupq_n_u64(0), v),
            vreinterpretq_u64_p128(top),
        )
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn reduce([lo, both, hi]: [uint64x2_t; 3]) -> u128 {
        // Fold X^128 = X^7 + X^2 + X + 1 twice, starting at bit 192.
        let mid = veorq_u64(veorq_u64(lo, both), veorq_u64(hi, fold(hi)));
        vreinterpretq_p128_u64(veorq_u64(lo, fold(mid)))
    }

    /// Apply the trace-dual basis change and multiply each column by scale.
    ///
    /// # Safety
    /// The caller must first check that `available()` returns true.
    #[target_feature(enable = "neon,aes")]
    pub(crate) unsafe fn transform(rows: &mut [u128; 128], scale: u128) {
        numerators(rows);
        for v in rows {
            *v = reduce(parts(*v, scale));
        }
    }

    /// Contract the trace-dual numerators with a pre-scaled vector.
    ///
    /// # Safety
    /// The caller must first check that `available()` returns true.
    #[target_feature(enable = "neon,aes")]
    pub(crate) unsafe fn dot_numerators(rows: &mut [u128; 128], v: &[u128; 128]) -> u128 {
        numerators(rows);
        let mut sum = [vdupq_n_u64(0); 3];
        for (&a, &b) in rows.iter().zip(v) {
            let [l, m, h] = parts(a, b);
            sum[0] = veorq_u64(sum[0], l);
            sum[1] = veorq_u64(sum[1], m);
            sum[2] = veorq_u64(sum[2], h);
        }
        reduce(sum)
    }
}

#[cfg(all(
    test,
    any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_endian = "little")
    )
))]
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

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
mod arm_tests {
    use super::*;

    // A scalar reference independent of both the production field and PMULL.
    fn product(mut a: u128, mut b: u128) -> u128 {
        let mut z = 0;
        for _ in 0..128 {
            if b & 1 != 0 {
                z ^= a;
            }
            b >>= 1;
            a = (a << 1) ^ if a >> 127 == 0 { 0 } else { 0x87 };
        }
        z
    }

    #[test]
    fn unaligned_pack_handles_every_tail_length() {
        if !available() {
            return;
        }
        let mut input = [false; 387];
        for (i, bit) in input.iter_mut().enumerate() {
            *bit = ((i * 193 + 17) % 257) & 4 != 0;
        }
        for n in 0..=384 {
            let bits = &input[3..3 + n];
            // SAFETY: available() verifies the target features. Unaligned
            // slices are supported, including an empty final chunk.
            let got = unsafe { pack(bits) };
            assert_eq!(got.len(), n.div_ceil(128));
            for i in 0..got.len() * 128 {
                let expected = bits.get(i).copied().unwrap_or(false);
                assert_eq!((got[i / 128] >> (i % 128)) & 1, expected as u128);
            }
        }
    }

    #[test]
    fn forward_and_transposed_projection_match_scalar() {
        if !available() {
            return;
        }
        let mut seed = 0xe0d4_f752_ebb1_8a53_34c1_22a2_07ef_1639u128;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 27;
            seed
        };
        let gamma: [u128; 128] = std::array::from_fn(|_| next());
        for scale in [0, 1, 1 << 127, u128::MAX, next()] {
            let scaled = gamma.map(|v| product(v, scale));
            let mut actual_transpose = [0u128; 128];
            let mut expected_transpose = [0u128; 128];
            for width in [128, 128, 41] {
                let mut tile = [0u128; 128];
                tile[128 - width..].fill_with(&mut next);
                let word = next();
                let mut expected_dot = 0;
                for i in 0..128 {
                    let mut u = 0;
                    for (j, &row) in tile.iter().enumerate() {
                        u |= ((row >> i) & 1) << j;
                    }
                    let coeff = product(scale, u ^ (u >> 121) ^ (u >> 126) ^ (u >> 127));
                    expected_dot ^= product(gamma[i], coeff);
                    expected_transpose[i] ^= product(word, coeff);
                }
                let mut copy = tile;
                // SAFETY: feature checks above, both inputs span 128 rows.
                let actual_dot = unsafe { dot_numerators(&mut copy, &scaled) };
                assert_eq!(actual_dot, expected_dot);
                // SAFETY: same features, complete tile with zero padding.
                unsafe { transform(&mut tile, product(scale, word)) };
                for (v, t) in actual_transpose.iter_mut().zip(tile) {
                    *v ^= t;
                }
            }
            assert_eq!(actual_transpose, expected_transpose);
        }
    }
}
