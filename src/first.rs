//! Prover-only packed chi reductions. The first three sumcheck variables
//! index blocks, not wires. All memory indices depend on public dimensions.
use crate::mul;
type Row = [u64; 25];
const ZERO: Row = [0; 25];

#[inline]
fn add(out: &mut [u128; 3], [p, t, r]: [u128; 3], w: &[u128]) {
    // Evaluate the quadratic at 0, 1 and infinity before multiplying by W.
    let q = p ^ t ^ r;
    let dw = w[0] ^ w[1];
    out[0] ^= mul(w[0], p);
    out[1] ^= mul(dw, p) ^ mul(w[0], q);
    out[2] ^= mul(dw, q) ^ mul(w[0], r);
}

struct Dot {
    // Eight public GF128 weights per group, split into 64-bit halves.
    wires: Vec<[[u64; 8]; 2]>,
}

impl Dot {
    fn new(wire: &[u128]) -> Self {
        let wires = wire[..1600]
            .chunks_exact(8)
            .map(|s| {
                [
                    std::array::from_fn(|i| s[i] as u64),
                    std::array::from_fn(|i| (s[i] >> 64) as u64),
                ]
            })
            .collect();
        Self { wires }
    }

    fn apply<const N: usize>(&self, rows: &[Row; N]) -> [u128; N] {
        #[cfg(target_arch = "x86_64")]
        if std::is_x86_feature_detected!("avx512f") {
            // SAFETY: CPU feature checked. Each half is exactly 64 bytes.
            return unsafe { self.vector(rows) };
        }
        #[cfg(target_arch = "aarch64")]
        if std::arch::is_aarch64_feature_detected!("neon") {
            // SAFETY: the feature check precedes the NEON call.
            return unsafe { self.neon(rows) };
        }
        self.scalar(rows)
    }

    fn scalar<const N: usize>(&self, rows: &[Row; N]) -> [u128; N] {
        std::array::from_fn(|k| {
            let mut t = 0;
            for (j, w) in self.wires.iter().enumerate() {
                let bits = rows[k][j / 8] >> (8 * (j % 8));
                for i in 0..8 {
                    let f = w[0][i] as u128 | ((w[1][i] as u128) << 64);
                    t ^= f & 0u128.wrapping_sub(((bits >> i) & 1) as u128);
                }
            }
            t
        })
    }

    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "neon")]
    unsafe fn neon<const N: usize>(&self, rows: &[Row; N]) -> [u128; N] {
        use std::arch::aarch64::*;
        // Each mask selects two neighboring weights. Accumulate even and
        // odd wires separately, with one register per half of the field.
        let first = vcombine_u64(vdup_n_u64(1), vdup_n_u64(2));
        let masks = [
            first,
            vshlq_n_u64::<2>(first),
            vshlq_n_u64::<4>(first),
            vshlq_n_u64::<6>(first),
        ];
        let mut sums = [[vdupq_n_u64(0); 2]; N];
        for (j, w) in self.wires.iter().enumerate() {
            let bits = rows
                .each_ref()
                .map(|row| vdupq_n_u64(row[j / 8] >> (8 * (j % 8))));
            for (pair, mask) in masks.iter().enumerate() {
                // SAFETY: each weight array contains eight initialized u64s.
                // The last pair starts at element 6. Loads may be unaligned.
                let lo = unsafe { vld1q_u64(w[0].as_ptr().add(2 * pair)) };
                let hi = unsafe { vld1q_u64(w[1].as_ptr().add(2 * pair)) };
                for k in 0..N {
                    let selected = vtstq_u64(bits[k], *mask);
                    sums[k][0] = veorq_u64(sums[k][0], vandq_u64(lo, selected));
                    sums[k][1] = veorq_u64(sums[k][1], vandq_u64(hi, selected));
                }
            }
        }
        sums.map(|[lo, hi]| {
            let even = vzip1q_u64(lo, hi);
            let odd = vzip2q_u64(lo, hi);
            let result = veorq_u64(even, odd);
            vgetq_lane_u64::<0>(result) as u128 | ((vgetq_lane_u64::<1>(result) as u128) << 64)
        })
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx512f")]
    unsafe fn vector<const N: usize>(&self, rows: &[Row; N]) -> [u128; N] {
        use std::arch::x86_64::*;
        let mut sum = [[_mm512_setzero_si512(); 2]; N];
        // Each little-endian lane is eight consecutive eight-bit masks.
        // The bits select only the XOR lanes, never a memory address.
        let packed: [&[u8; 200]; N] = std::array::from_fn(|k| {
            // SAFETY: x86_64 is little-endian. Each row is exactly 200
            // initialized bytes, and the borrowed arrays remain immutable.
            unsafe { &*rows[k].as_ptr().cast::<[u8; 200]>() }
        });
        for (j, w) in self.wires.iter().enumerate() {
            // SAFETY: full-width, unaligned loads of public weights.
            let lo = unsafe { _mm512_loadu_si512(w[0].as_ptr().cast()) };
            let hi = unsafe { _mm512_loadu_si512(w[1].as_ptr().cast()) };
            for k in 0..N {
                let mask = packed[k][j];
                sum[k][0] = _mm512_mask_xor_epi64(sum[k][0], mask, sum[k][0], lo);
                sum[k][1] = _mm512_mask_xor_epi64(sum[k][1], mask, sum[k][1], hi);
            }
        }
        let mut out = [0; N];
        for k in 0..N {
            for h in 0..2 {
                // SAFETY: vectors and arrays have identical size and all bits are valid.
                let words: [u64; 8] = unsafe { std::mem::transmute(sum[k][h]) };
                out[k] ^= (words.into_iter().fold(0, |v, w| v ^ w) as u128) << (64 * h);
            }
        }
        out
    }
}

#[inline]
fn terms<const LINEAR: bool>(a: &Row, b: &Row) -> [Row; 3] {
    let mut t = [ZERO; 3];
    for y in (0..25).step_by(5) {
        for x in 0..5 {
            let i = y + x;
            let k = y + (x + 1) % 5;
            let l = y + (x + 2) % 5;
            t[0][i] = a[k] & a[l];
            t[1][i] = b[k] & b[l];
            if LINEAR {
                t[0][i] ^= a[i] ^ a[l];
                t[1][i] ^= b[i] ^ b[l];
            }
            t[2][i] = (a[k] ^ b[k]) & (a[l] ^ b[l]);
        }
    }
    t
}

pub(super) fn first(
    a: &[Row],
    block: &[u128],
    wire: &[u128],
    values: &mut Vec<[u128; 3]>,
) -> [u128; 3] {
    let dot = Dot::new(wire);
    let mut out = [0; 3];
    for (j, pair) in a.chunks(2).enumerate() {
        let t = terms::<true>(&pair[0], pair.get(1).unwrap_or(&ZERO));
        let qs = dot.apply(&t);
        values.push(qs);
        add(&mut out, qs, &block[2 * j..]);
    }
    out
}

pub(super) fn second(
    a: &[Row],
    block: &[u128],
    wire: &[u128],
    x: u128,
    values: &mut Vec<[u128; 3]>,
) -> [u128; 3] {
    let dot = Dot::new(wire);
    let mut out = [0; 3];
    for (j, four) in a.chunks(4).enumerate() {
        let u = &four[0];
        let v = four.get(1).unwrap_or(&ZERO);
        let s = four.get(2).unwrap_or(&ZERO);
        let t = four.get(3).unwrap_or(&ZERO);
        // Only the leading coefficient of the new quadratic is missing.
        let du = std::array::from_fn(|i| u[i] ^ s[i]);
        let dv = std::array::from_fn(|i| v[i] ^ t[i]);
        let inf = dot.apply(&terms::<false>(&du, &dv));
        let val = super::dense::interpolate_pair(values, j, x, super::dense::evaluate(inf, x));
        values[j] = val;
        add(&mut out, val, &block[2 * j..]);
    }
    values.truncate(a.len().div_ceil(4));
    out
}

/// The third round still needs only the leading coefficient for each pair.
/// For each group of eight, take the difference along the third axis.
/// The homogeneous chi projection on this difference is quadratic in
/// both earlier challenges. Evaluate its three triples on packed lanes.
pub(super) fn third(
    a: &[Row],
    block: &[u128],
    wire: &[u128],
    x: u128,
    y: u128,
    values: &mut Vec<[u128; 3]>,
) -> [u128; 3] {
    use super::dense::{evaluate, interpolate_pair};
    let dot = Dot::new(wire);
    let mut out = [0; 3];
    let diff = |a: &Row, b: &Row| -> Row { std::array::from_fn(|i| a[i] ^ b[i]) };
    for (j, eight) in a.chunks(8).enumerate() {
        let lane = |i: usize| eight.get(i).unwrap_or(&ZERO);
        let [u, v, s, t]: [Row; 4] = std::array::from_fn(|i| diff(lane(i), lane(i + 4)));
        let pair = |a: &Row, b: &Row| evaluate(dot.apply(&terms::<false>(a, b)), x);
        let inf = evaluate(
            [
                pair(&u, &v),
                pair(&s, &t),
                pair(&diff(&u, &s), &diff(&v, &t)),
            ],
            y,
        );
        let val = interpolate_pair(values, j, y, inf);
        values[j] = val;
        add(&mut out, val, &block[2 * j..]);
    }
    values.truncate(a.len().div_ceil(8));
    out
}

#[test]
fn first_three_block_rounds_match_dense() {
    let mut seed = 0x49deea5b686fde1eb0398573ec439cbau128;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 43;
        seed
    };
    let rows: Vec<Row> = (0..591)
        .map(|_| std::array::from_fn(|_| next() as u64))
        .collect();
    let weights: Vec<_> = (0..1024).map(|_| next()).collect();
    let wire: Vec<_> = (0..2048).map(|_| next()).collect();
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 151, 182, 484, 591] {
        let a = &rows[..n];
        let mut values = Vec::new();
        let mut wide: Vec<_> = a
            .iter()
            .flat_map(|row| (0..1600).map(move |i| ((row[i / 64] >> (i % 64)) & 1) as u128))
            .collect();
        assert_eq!(
            first(a, &weights, &wire, &mut values),
            super::dense::cubic(&wide, &weights, &wire)
        );
        let x = next();
        let w: Vec<_> = weights
            .chunks_exact(2)
            .map(|v| v[0] ^ mul(x, v[0] ^ v[1]))
            .collect();
        super::dense::fold(&mut wide, x);
        assert_eq!(
            second(a, &w, &wire, x, &mut values),
            super::dense::cubic(&wide, &w, &wire)
        );
        let y = next();
        let w: Vec<_> = w
            .chunks_exact(2)
            .map(|v| v[0] ^ mul(y, v[0] ^ v[1]))
            .collect();
        super::dense::fold(&mut wide, y);
        assert_eq!(
            third(a, &w, &wire, x, y, &mut values),
            super::dense::cubic(&wide, &w, &wire)
        );
        let z = next();
        super::dense::fold(&mut wide, z);
        assert_eq!(super::super::keccak::expand(a, x, y, z), wide);
    }
}

#[test]
fn packed_dot_matches_scalar_masks() {
    let wire = (0..1600)
        .map(|i| (i as u128).wrapping_mul(0xabc4b45094f62be16a5594fa1307def9))
        .collect::<Vec<_>>();
    let dot = Dot::new(&wire);
    let mixed =
        std::array::from_fn(|i| (i as u64).wrapping_mul(0xc6176debf4179283).rotate_left(13));
    let terms = [ZERO, [u64::MAX; 25], mixed];
    assert_eq!(dot.apply(&terms), dot.scalar(&terms));
}

#[cfg(all(test, target_arch = "aarch64"))]
#[test]
fn neon_dot_matches_scalar_at_wire_boundaries() {
    if !std::arch::is_aarch64_feature_detected!("neon") {
        return;
    }
    let weights: Vec<_> = (0..1600)
        .map(|i| ((i + 1) as u128).wrapping_mul(0xcedf2382ba67b82d5e7c60977b693a45))
        .collect();
    let dot = Dot::new(&weights);
    for bit in [0, 1, 6, 7, 8, 15, 16, 31, 32, 62, 63] {
        let single = [1u64 << bit; 25];
        let rows = [single, single.map(|w| !w), [0x5555_aaaa_5555_aaaa; 25]];
        // SAFETY: the CPU feature was checked above.
        assert_eq!(unsafe { dot.neon(&rows) }, dot.scalar(&rows));
    }
}
