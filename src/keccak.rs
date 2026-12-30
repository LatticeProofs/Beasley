//! SHAKE256 trace for a single 16-byte message and a profile-dependent output.
//! Each column of the trace holds one round boundary across all permutations.
//! A permutation uses 25 lanes in x + 5*y order, least significant bit first.

pub const BLOCKS: usize = super::params::BLOCKS;
pub(super) const STRIDE: usize = 2048;
const LAYER: usize = BLOCKS.next_power_of_two() * STRIDE;
pub(super) const RATE: usize = 136;
pub const OUT: usize = super::params::OUT_BITS.div_ceil(8);
const _: () = assert!(OUT.div_ceil(RATE) == BLOCKS && super::params::OUT_BITS % 8 == 0);

pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

const RHO: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// Domain suffix 1111, first pad bit, and final bit of the 1088-bit rate.
pub fn padding_bit(i: usize) -> u8 {
    matches!(i, 128..=132 | 1087) as u8
}

#[inline]
fn pi(x: usize, y: usize) -> usize {
    y + 5 * ((2 * x + 3 * y) % 5)
}

fn before_chi(a: &[u64; 25]) -> [u64; 25] {
    let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let mut b = [0; 25];
    for x in 0..5 {
        let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        for y in 0..5 {
            let i = x + 5 * y;
            b[pi(x, y)] = (a[i] ^ d).rotate_left(RHO[i]);
        }
    }
    b
}

#[inline]
fn write_lane(bits: &mut [u8], word: u64) {
    for (z, v) in bits[..64].iter_mut().enumerate() {
        *v = ((word >> z) & 1) as u8;
    }
}

#[inline]
fn read_lane(bits: &[u8]) -> u64 {
    bits[..64]
        .iter()
        .enumerate()
        .fold(0, |v, (z, &b)| v | ((b as u64) << z))
}

fn write_block(dst: &mut [u8], a: &[u64; 25]) {
    for (bits, &lane) in dst.chunks_exact_mut(64).zip(a) {
        write_lane(bits, lane);
    }
}

/// Layer 0 contains the padded input, then the previous squeeze block's final
/// state. Layers 1..=24 are the states after iota. All unused wires stay zero.
#[cfg(test)]
pub fn trace(x: &[u8; 16]) -> Vec<Vec<u8>> {
    let mut layers = vec![vec![0u8; LAYER]; 25];
    let mut a = [0u64; 25];
    a[0] = u64::from_le_bytes(x[..8].try_into().unwrap());
    a[1] = u64::from_le_bytes(x[8..].try_into().unwrap());
    a[2] = 0x1f;
    a[RATE / 8 - 1] = 1 << 63;

    for block in 0..BLOCKS {
        let start = block * STRIDE;
        write_block(&mut layers[0][start..start + STRIDE], &a);
        for (layer, rc) in layers[1..].iter_mut().zip(RC) {
            let b = before_chi(&a);
            for row in (0..25).step_by(5) {
                for x in 0..5 {
                    a[row + x] = b[row + x] ^ (!b[row + (x + 1) % 5] & b[row + (x + 2) % 5]);
                }
            }
            a[0] ^= rc;
            write_block(&mut layer[start..start + STRIDE], &a);
        }
    }
    layers
}

/// Apply theta, rho and pi to each block and align the three inputs to chi.
/// The second operand here is the uncomplemented neighbor at x+1.
#[cfg(test)]
pub fn chi_inputs(input: &[u8]) -> [Vec<u8>; 3] {
    assert_eq!(input.len(), LAYER);
    let mut outputs: [Vec<u8>; 3] = std::array::from_fn(|_| vec![0; LAYER]);
    for (block, src) in input.chunks_exact(STRIDE).enumerate() {
        let a = std::array::from_fn(|i| read_lane(&src[i * 64..]));
        let b = before_chi(&a);
        for (shift, out) in outputs.iter_mut().enumerate() {
            for row in (0..25).step_by(5) {
                for x in 0..5 {
                    let offset = block * STRIDE + (row + x) * 64;
                    write_lane(&mut out[offset..offset + 64], b[row + (x + shift) % 5]);
                }
            }
        }
    }
    outputs
}

/// Adjoint on one 2048-wire block of the three linear maps above, batched
/// with field weights (1, alpha, alpha2). Padded coordinates are ignored.
#[cfg(test)]
pub fn transpose(w: &[u128], alpha: u128, alpha2: u128) -> Vec<u128> {
    transpose_with(|i, j, k| w[i] ^ crate::mul(alpha, w[j]) ^ crate::mul(alpha2, w[k]))
}

/// Adjoint for F=W(A+C), D=WB, G=C combined as F+alpha D+alpha² G.
/// e is the wire equality tensor and weighted is e times W. W includes
/// all contracted block weights, even if that public scalar vanishes.
pub(super) fn transpose_weighted(e: &[u128], weighted: &[u128], alpha: u128) -> Vec<u128> {
    assert_eq!(e.len(), STRIDE);
    assert_eq!(weighted.len(), STRIDE);
    let alpha2 = crate::mul(alpha, alpha);
    transpose_with(|i, j, k| {
        weighted[i] ^ crate::mul(alpha, weighted[j]) ^ weighted[k] ^ crate::mul(alpha2, e[k])
    })
}

fn transpose_with(weight: impl Fn(usize, usize, usize) -> u128) -> Vec<u128> {
    let mut result = vec![0u128; STRIDE];
    let mut col = [[0u128; 64]; 5];
    for y in 0..5 {
        for x in 0..5 {
            let i = x + 5 * y;
            let j = pi(x, y);
            let row = (j / 5) * 5;
            for z in 0..64 {
                let r = (z + RHO[i] as usize) % 64;
                // A bit in lane j is the +1 and +2 neighbor of j-1 and j-2.
                let v = weight(
                    j * 64 + r,
                    (row + (j + 4) % 5) * 64 + r,
                    (row + (j + 3) % 5) * 64 + r,
                );
                result[i * 64 + z] = v;
                col[x][z] ^= v;
            }
        }
    }
    // Theta adds a column parity to x+1, and its left rotation to x-1.
    for y in 0..5 {
        for x in 0..5 {
            for z in 0..64 {
                result[(x + 5 * y) * 64 + z] ^=
                    col[(x + 1) % 5][z] ^ col[(x + 4) % 5][(z + 1) % 64];
            }
        }
    }
    result
}

pub fn squeeze(last: &[u8]) -> Vec<u8> {
    assert_eq!(last.len(), LAYER);
    let mut out = Vec::with_capacity(OUT);
    for block in last.chunks_exact(STRIDE).take(BLOCKS) {
        let count = RATE.min(OUT - out.len());
        for pos in (0..count).step_by(8) {
            let word = read_lane(&block[pos * 8..]);
            out.extend_from_slice(&word.to_le_bytes()[..(count - pos).min(8)]);
        }
    }
    assert_eq!(out.len(), OUT);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_shake256_trace() {
        let x = std::array::from_fn(|i| i as u8);
        let layers = trace(&x);
        let out = squeeze(&layers[24]);
        // Independent hashlib.shake_256 anchors cover the first and last rate blocks.
        assert_eq!(
            u128::from_be_bytes(out[..16].try_into().unwrap()),
            0x11a535d23a5aa23d22f8a025ad4253c6
        );
        assert_eq!(
            u128::from_be_bytes(out[OUT - 16..].try_into().unwrap()),
            match super::super::params::M {
                5 => 0x4485e3e492e363b9dafcf1685856fce3,
                6 => 0xb075f72033142554a70687d18454144b,
                9 => 0x2d01c419323911592233e30bc5a2bd10,
                11 => 0x7d73160e85605644d95086f22c96abae,
                _ => unreachable!(),
            }
        );
        let reference = crate::xof(&x, OUT);
        assert_eq!(reference.len(), OUT);
        for (i, (a, b)) in out.chunks(RATE).zip(reference.chunks(RATE)).enumerate() {
            assert_eq!(a, b, "squeeze block {i}");
        }
        for i in 0..STRIDE {
            let msg = if i < 128 {
                (x[i / 8] >> (i % 8)) & 1
            } else {
                0
            };
            assert_eq!(layers[0][i], msg ^ padding_bit(i));
        }
        assert_eq!(
            &layers[0][STRIDE..BLOCKS * STRIDE],
            &layers[24][..(BLOCKS - 1) * STRIDE]
        );
        for layer in &layers {
            assert!(layer[BLOCKS * STRIDE..].iter().all(|&v| v == 0));
            assert!(layer
                .chunks_exact(STRIDE)
                .all(|b| b[1600..].iter().all(|&v| v == 0)));
        }
    }

    #[test]
    fn chi_adjoint() {
        let mut r = 0x2f6578616d706c65_u128;
        let mut next = || {
            r ^= r << 23;
            r ^= r >> 17;
            r ^= r << 26;
            r
        };
        let mut input = vec![0u8; LAYER];
        let start = 147 * STRIDE;
        for v in &mut input[start..start + 1600] {
            *v = (next() & 1) as u8;
        }
        let w: Vec<u128> = (0..STRIDE).map(|_| next()).collect();
        let [a, b, c] = chi_inputs(&input);
        let dot = |v: &[u128], t: &[u8]| {
            v.iter()
                .zip(&t[start..start + STRIDE])
                .fold(0, |s, (&k, &x)| if x == 1 { s ^ k } else { s })
        };
        for (alpha, alpha2) in [(0, 0), (1, 0), (0, 1), (next(), next())] {
            let t = transpose(&w, alpha, alpha2);
            assert!(t[1600..].iter().all(|&v| v == 0));
            let expected =
                dot(&w, &a) ^ crate::mul(alpha, dot(&w, &b)) ^ crate::mul(alpha2, dot(&w, &c));
            assert_eq!(dot(&t, &input), expected);
        }
        let e: Vec<u128> = (0..STRIDE).map(|_| next()).collect();
        for prefix in [0, 1, next()] {
            let t: Vec<u128> = w
                .iter()
                .zip(&e)
                .map(|(&x, &y)| crate::mul(prefix, crate::mul(x, y)))
                .collect();
            for alpha in [0, 1, next()] {
                let mapped = transpose_weighted(&e, &t, alpha);
                let expected = dot(&t, &a)
                    ^ dot(&t, &c)
                    ^ crate::mul(alpha, dot(&t, &b))
                    ^ crate::mul(crate::mul(alpha, alpha), dot(&e, &c));
                assert_eq!(dot(&mapped, &input), expected);
                assert!(mapped[1600..].iter().all(|&v| v == 0));
            }
        }
    }
}

/// Keccak-f inputs to chi in raw lane form, plus one output layer for the
/// commitment. Raw lanes let the first three block rounds operate on bits.
pub fn packed_trace(x: &[u8; 16]) -> (Vec<Vec<[u64; 25]>>, Vec<u8>) {
    let mut rows: Vec<_> = (0..24).map(|_| Vec::with_capacity(BLOCKS)).collect();
    let mut last = vec![0; LAYER];
    let mut a = [0u64; 25];
    a[0] = u64::from_le_bytes(x[..8].try_into().unwrap());
    a[1] = u64::from_le_bytes(x[8..].try_into().unwrap());
    a[2] = 0x1f;
    a[RATE / 8 - 1] = 1 << 63;
    for block in 0..BLOCKS {
        for (dest, rc) in rows.iter_mut().zip(RC) {
            let b = before_chi(&a);
            dest.push(b);
            for row in (0..25).step_by(5) {
                for j in 0..5 {
                    a[row + j] = b[row + j] ^ (!b[row + (j + 1) % 5] & b[row + (j + 2) % 5]);
                }
            }
            a[0] ^= rc;
        }
        write_block(&mut last[block * STRIDE..(block + 1) * STRIDE], &a);
    }
    (rows, last)
}

/// Expand groups after three block challenges. This uses fixed addresses
/// for every bit, including the last incomplete group and its missing rows.
pub(super) fn expand(rows: &[[u64; 25]], x: u128, y: u128, z: u128) -> Vec<u128> {
    let xy = crate::mul(x, y);
    let low = [1 ^ x ^ y ^ xy, x ^ xy, y ^ xy, xy];
    let mut basis = [0; 8];
    for i in 0..4 {
        basis[i + 4] = crate::mul(low[i], z);
        basis[i] = low[i] ^ basis[i + 4];
    }
    let mut out = vec![0; rows.len().div_ceil(8) * 1600];
    for (g, dst) in rows.chunks(8).zip(out.chunks_exact_mut(1600)) {
        let a: [&[u64; 25]; 8] = std::array::from_fn(|i| g.get(i).unwrap_or(&[0; 25]));
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("avx512f") {
            // SAFETY: checked the CPU, and each lane has 64 output elements.
            unsafe { expand_vector(a, &basis, dst.try_into().unwrap()) };
            continue;
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if std::arch::is_aarch64_feature_detected!("neon") {
            // SAFETY: NEON is available and the output contains 1600 fields.
            unsafe { expand_neon(a, &basis, dst.try_into().unwrap()) };
            continue;
        }
        expand_scalar(a, &basis, dst);
    }
    out
}

fn expand_scalar(a: [&[u64; 25]; 8], basis: &[u128; 8], dst: &mut [u128]) {
    for (i, v) in dst.iter_mut().enumerate() {
        *v = (0..8).fold(0, |acc, k| {
            acc ^ (basis[k] & 0u128.wrapping_sub(((a[k][i / 64] >> (i % 64)) & 1) as u128))
        });
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[target_feature(enable = "neon")]
unsafe fn expand_neon(a: [&[u64; 25]; 8], basis: &[u128; 8], dst: &mut [u128; 1600]) {
    use std::arch::aarch64::*;
    // Contract two wires together. Neither the memory addresses nor the
    // order in which the eight basis elements are used depend on row bits.
    let low = basis.map(|x| vdupq_n_u64(x as u64));
    let high = basis.map(|x| vdupq_n_u64((x >> 64) as u64));
    for j in 0..25 {
        let words = a.map(|row| vdupq_n_u64(row[j]));
        let mut mask = vcombine_u64(vdup_n_u64(1), vdup_n_u64(2));
        for z in (0..64).step_by(2) {
            let mut lo = vdupq_n_u64(0);
            let mut hi = vdupq_n_u64(0);
            for k in 0..8 {
                let selected = vtstq_u64(words[k], mask);
                lo = veorq_u64(lo, vandq_u64(low[k], selected));
                hi = veorq_u64(hi, vandq_u64(high[k], selected));
            }
            // SAFETY: z <= 62. Each zipped pair is one little-endian u128.
            unsafe {
                let dst = dst.as_mut_ptr().add(64 * j + z);
                vst1q_u64(dst.cast(), vzip1q_u64(lo, hi));
                vst1q_u64(dst.add(1).cast(), vzip2q_u64(lo, hi));
            }
            mask = vshlq_n_u64::<2>(mask);
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn expand_vector(a: [&[u64; 25]; 8], basis: &[u128; 8], dst: &mut [u128; 1600]) {
    use std::arch::x86_64::*;
    let b = basis.map(|v| _mm512_broadcast_i32x4(_mm_set_epi64x((v >> 64) as i64, v as i64)));
    for j in 0..25 {
        // Broadcast each lane once. Move a four-bit window across all
        // eight rows in lockstep, keeping every source access sequential.
        let words = a.map(|row| _mm512_set1_epi64(row[j] as i64));
        let mut masks = _mm512_set_epi64(8, 8, 4, 4, 2, 2, 1, 1);
        for shift in (0..64).step_by(4) {
            let mut t = _mm512_setzero_si512();
            for k in 0..8 {
                let flags = _mm512_test_epi64_mask(words[k], masks);
                t = _mm512_mask_xor_epi64(t, flags, t, b[k]);
            }
            // SAFETY: j<25 and shift<=60, exactly four consecutive u128s.
            unsafe { _mm512_storeu_si512(dst.as_mut_ptr().add(j * 64 + shift).cast(), t) };
            masks = _mm512_slli_epi64::<4>(masks);
        }
    }
}

#[test]
fn packed_trace_and_expansion_agree_with_full_trace() {
    let x = std::array::from_fn(|i| (i * 17 + 13) as u8);
    let (packed, last) = packed_trace(&x);
    let dense = trace(&x);
    assert_eq!(dense[24], last);
    for (r, rows) in packed.iter().enumerate() {
        let [a, _, _] = chi_inputs(&dense[r]);
        for (block, row) in rows.iter().enumerate() {
            for (j, &v) in row.iter().enumerate() {
                assert_eq!(v, read_lane(&a[block * STRIDE + j * 64..]));
            }
        }
    }
    for (x, y, z) in [
        (0, 1, 0),
        (1, 0, 1),
        (u128::MAX, 0, 0),
        (
            0x6d72e87ac13d4f5ad06c661a4819fa10,
            0x15ce861b92ba07c7bdd6efe44bba3203,
            0x482c062797c678a52c0d2a671bc62183,
        ),
    ] {
        let data = expand(&packed[0], x, y, z);
        let [a, _, _] = chi_inputs(&dense[0]);
        for (i, &v) in data.iter().enumerate() {
            let bit = |k: usize| a[(8 * (i / 1600) + k) * STRIDE + i % 1600] as u128;
            let pair = |k: usize| bit(k) ^ crate::mul(bit(k) ^ bit(k + 1), x);
            let four = |k: usize| pair(k) ^ crate::mul(pair(k) ^ pair(k + 2), y);
            assert_eq!(v, four(0) ^ crate::mul(four(0) ^ four(4), z));
        }
    }
}

#[cfg(all(test, target_arch = "aarch64", target_endian = "little"))]
#[test]
fn neon_expand_matches_scalar_for_partial_groups() {
    if !std::arch::is_aarch64_feature_detected!("neon") {
        return;
    }
    let rows: [[u64; 25]; 8] = std::array::from_fn(|k| {
        std::array::from_fn(|j| 0x8000_0000_0000_0001u64.rotate_left((j * 7 + k * 13) as u32))
    });
    let basis = std::array::from_fn(|i| {
        0x428549bc6c2b302ea5219eac79cfa318u128.rotate_left((19 * i) as u32)
    });
    for n in 0..=8 {
        let a = std::array::from_fn(|i| rows[..n].get(i).unwrap_or(&[0; 25]));
        let mut scalar = [0u128; 1600];
        let mut vector = [u128::MAX; 1600];
        expand_scalar(a, &basis, &mut scalar);
        // SAFETY: the CPU feature was checked above.
        unsafe { expand_neon(a, &basis, &mut vector) };
        assert_eq!(vector, scalar, "partial group of {n}");
    }
}
