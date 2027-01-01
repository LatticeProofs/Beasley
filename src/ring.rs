//! Arithmetic in Z_q[X]/(X^512+1), for one residue at a time.
//!
//! Inputs and outputs are canonical residues in coefficient order. Matrices
//! are row-major. Adjacent coefficients of one ring element are contiguous.

use std::sync::OnceLock;

const N: usize = 512;
const GOLD: u64 = (u64::MAX - (1 << 32)) + 2;
const Q1: u64 = (1 << 57) - 5 * (1 << 12) + 1;
const Q2: u64 = (1 << 57) - 13 * (1 << 13) + 1;

#[inline(always)]
pub fn add(q: u64, a: u64, b: u64) -> u64 {
    let (sum, carry) = a.overflowing_add(b);
    if carry || sum >= q {
        sum.wrapping_sub(q)
    } else {
        sum
    }
}

#[inline(always)]
pub fn sub(q: u64, a: u64, b: u64) -> u64 {
    let (diff, borrow) = a.overflowing_sub(b);
    if borrow {
        diff.wrapping_add(q)
    } else {
        diff
    }
}

#[inline(always)]
pub fn mul(q: u64, a: u64, b: u64) -> u64 {
    let x = (a as u128) * (b as u128);
    if q == GOLD {
        // 2^64 = 2^32 - 1 and 2^96 = -1 in the Goldilocks field.
        let lo = x as u64;
        let hi = (x >> 64) as u64;
        let eps = (1u64 << 32) - 1;
        // lo - (hi >> 32) may still exceed q. Adding the second
        // term yields at most 2^64-1 + eps^2 = 2q-2, so one
        // conditional subtraction in add() suffices.
        add(GOLD, sub(GOLD, lo, hi >> 32), (hi & eps) * eps)
    } else {
        reduce57(q, x)
    }
}

/// A single reduction for a product or a short sum of products.
/// For x below 2^118 the second fold is below 2^57 + 2^38.
#[inline(always)]
pub fn reduce57(q: u64, x: u128) -> u64 {
    debug_assert!(x < (1u128 << 118));
    debug_assert!(q == Q1 || q == Q2);
    // q = 2^57 - e, e < 2^17. Fold twice. The result is < 2q.
    const MASK: u64 = (1 << 57) - 1;
    let e = (1 << 57) - q;
    let y = (x as u64 & MASK) as u128 + (x >> 57) * e as u128;
    let z = (y as u64 & MASK) + (y >> 57) as u64 * e;
    if z >= q {
        z - q
    } else {
        z
    }
}

pub fn pow(q: u64, mut a: u64, mut n: u64) -> u64 {
    let mut z = 1;
    while n > 0 {
        if n & 1 == 1 {
            z = mul(q, z, a);
        }
        a = mul(q, a, a);
        n >>= 1;
    }
    z
}

#[derive(Clone, Copy)]
struct Twiddle {
    root: u64,
    shoup: u64,
}

impl Twiddle {
    fn new(q: u64, root: u64) -> Self {
        Self {
            root,
            shoup: if q == GOLD {
                0
            } else {
                (((root as u128) << 64) / q as u128) as u64
            },
        }
    }

    // For the 57-bit primes, the approximate quotient is either the true
    // quotient or one less. The low word therefore contains the full
    // residue in [0, 2q), even when x has not been reduced.
    #[inline(always)]
    fn times<const Q: u64>(self, x: u64) -> u64 {
        if Q == GOLD {
            return mul(GOLD, x, self.root);
        }
        let approx = (x as u128 * self.shoup as u128 >> 64) as u64;
        x.wrapping_mul(self.root)
            .wrapping_sub(approx.wrapping_mul(Q))
    }
}

struct Plan {
    roots: [Twiddle; N],
    inverse: [Twiddle; N],
    scale: Twiddle,
}

impl Plan {
    fn new(q: u64) -> Self {
        let generator = if q == GOLD { 7 } else { 5 };
        let psi = pow(q, generator, (q - 1) / (2 * N as u64));
        assert_eq!(pow(q, psi, N as u64), q - 1);
        let table = |root| {
            let mut values = [Twiddle::new(q, 0); N];
            let mut x = 1;
            for j in 0..N {
                values[j.reverse_bits() >> (usize::BITS - N.trailing_zeros())] = Twiddle::new(q, x);
                x = mul(q, x, root);
            }
            values
        };
        Self {
            roots: table(psi),
            inverse: table(pow(q, psi, q - 2)),
            scale: Twiddle::new(q, pow(q, N as u64, q - 2)),
        }
    }

    fn for_modulus(q: u64) -> &'static Self {
        static GOLD_PLAN: OnceLock<Plan> = OnceLock::new();
        static FIRST: OnceLock<Plan> = OnceLock::new();
        static SECOND: OnceLock<Plan> = OnceLock::new();
        match q {
            GOLD => &GOLD_PLAN,
            Q1 => &FIRST,
            Q2 => &SECOND,
            _ => panic!("unsupported ring modulus"),
        }
        .get_or_init(|| Self::new(q))
    }

    // Fixed-size stages expose the short butterflies to the optimizer.
    // At each forward stage for the 57-bit primes, x and y start in
    // [0, 4q), and the outputs remain in [0, 4q). In the inverse direction
    // both inputs and outputs lie in [0, 2q). Goldilocks uses canonical
    // twiddle products and keeps the full machine word between stages.
    #[inline(always)]
    fn stage<const Q: u64, const SIZE: usize, const INVERSE: bool>(&self, a: &mut [u64]) {
        let groups = N / SIZE;
        let twice = Q.wrapping_mul(2); // Used only for 57-bit primes.
        let table = if INVERSE { &self.inverse } else { &self.roots };
        for (chunk, &w) in a.chunks_exact_mut(SIZE).zip(&table[groups..2 * groups]) {
            let (lo, hi) = chunk.split_at_mut(SIZE / 2);
            for (x, y) in lo.iter_mut().zip(hi) {
                if INVERSE {
                    if Q == GOLD {
                        let diff = sub(GOLD, *x, *y);
                        *x = add(GOLD, *x, *y);
                        *y = w.times::<Q>(diff);
                    } else {
                        let diff = *x + twice - *y;
                        let sum = *x + *y;
                        *x = if sum >= twice { sum - twice } else { sum };
                        *y = w.times::<Q>(diff);
                    }
                } else {
                    let t = w.times::<Q>(*y);
                    if Q == GOLD {
                        // x fits in one word and t < GOLD. Correcting only
                        // an overflow or borrow keeps both outputs in range.
                        let (sum, carry) = x.overflowing_add(t);
                        *y = sub(GOLD, *x, t);
                        *x = sum.wrapping_add((carry as u64) * 0xffff_ffff);
                    } else {
                        let a = if *x >= twice { *x - twice } else { *x };
                        *y = a + twice - t;
                        *x = a + t;
                    }
                }
            }
        }
    }

    // Evaluate at the odd powers of psi in bit-reversed order. The
    // pointwise multiplier accepts two full words for Goldilocks or two
    // unreduced values below 4q for the 57-bit primes. In the latter case
    // the product is below 2^118, and the second fold is below 2^57+2^38.
    fn forward<const Q: u64>(&self, a: &mut [u64]) {
        debug_assert_eq!(a.len(), N);
        self.stage::<Q, 512, false>(a);
        self.stage::<Q, 256, false>(a);
        self.stage::<Q, 128, false>(a);
        self.stage::<Q, 64, false>(a);
        self.stage::<Q, 32, false>(a);
        self.stage::<Q, 16, false>(a);
        self.stage::<Q, 8, false>(a);
        self.stage::<Q, 4, false>(a);
        self.stage::<Q, 2, false>(a);
    }

    fn inverse<const Q: u64>(&self, a: &mut [u64]) {
        debug_assert_eq!(a.len(), N);
        self.stage::<Q, 2, true>(a);
        self.stage::<Q, 4, true>(a);
        self.stage::<Q, 8, true>(a);
        self.stage::<Q, 16, true>(a);
        self.stage::<Q, 32, true>(a);
        self.stage::<Q, 64, true>(a);
        self.stage::<Q, 128, true>(a);
        self.stage::<Q, 256, true>(a);
        self.stage::<Q, 512, true>(a);
        for v in a {
            let z = self.scale.times::<Q>(*v);
            *v = if z >= Q { z - Q } else { z };
        }
    }
}

/// A fixed public matrix in the transform domain. Keep a separate instance
/// for each modulus. Only the public matrix and transform plan are retained.
#[derive(Clone)]
pub struct PreparedMatrix {
    q: u64,
    row_len: usize,
    entries: Vec<u64>,
}

impl PreparedMatrix {
    pub fn new(q: u64, matrix: &[u64], columns: usize) -> Self {
        let row_len = columns.checked_mul(N).expect("matrix row too large");
        assert!(row_len > 0 && matrix.len().is_multiple_of(row_len));
        debug_assert!(matrix.iter().all(|&x| x < q));
        let plan = Plan::for_modulus(q);
        let mut entries = matrix.to_vec();
        for a in entries.chunks_exact_mut(N) {
            match q {
                GOLD => plan.forward::<GOLD>(a),
                Q1 => plan.forward::<Q1>(a),
                Q2 => plan.forward::<Q2>(a),
                _ => unreachable!(),
            }
        }
        Self {
            q,
            row_len,
            entries,
        }
    }

    pub fn apply(&self, vector: &[u64]) -> Vec<u64> {
        assert_eq!(self.row_len, vector.len());
        product::<true>(self.q, &self.entries, vector)
    }
}

fn product<const PREPARED: bool>(q: u64, matrix: &[u64], vector: &[u64]) -> Vec<u64> {
    assert!(!vector.is_empty() && vector.len().is_multiple_of(N));
    assert!(matrix.len().is_multiple_of(vector.len()));
    debug_assert!(vector.iter().all(|&x| x < q));
    match q {
        GOLD => multiply::<GOLD, PREPARED>(matrix, vector),
        Q1 => multiply::<Q1, PREPARED>(matrix, vector),
        Q2 => multiply::<Q2, PREPARED>(matrix, vector),
        _ => panic!("unsupported ring modulus"),
    }
}

fn multiply<const Q: u64, const PREPARED: bool>(matrix: &[u64], vector: &[u64]) -> Vec<u64> {
    let plan = Plan::for_modulus(Q);
    let mut rhs = vector.to_vec();
    for x in rhs.chunks_exact_mut(N) {
        plan.forward::<Q>(x);
    }
    let mut output = vec![0; matrix.len() / vector.len() * N];
    // A single temporary polynomial keeps the one-shot path in cache.
    let mut temp = [0u64; N];
    for (dst, row) in output
        .chunks_exact_mut(N)
        .zip(matrix.chunks_exact(vector.len()))
    {
        for (a, b) in row.chunks_exact(N).zip(rhs.chunks_exact(N)) {
            let transformed = if PREPARED {
                a
            } else {
                temp.copy_from_slice(a);
                plan.forward::<Q>(&mut temp);
                &temp[..]
            };
            for ((v, &x), &y) in dst.iter_mut().zip(transformed).zip(b) {
                *v = add(Q, *v, mul(Q, x, y));
            }
        }
        plan.inverse::<Q>(dst);
    }
    output
}

/// Compute a product directly when the matrix is used only once.
pub fn apply(q: u64, matrix: &[u64], vector: &[u64]) -> Vec<u64> {
    debug_assert!(matrix.iter().all(|&x| x < q));
    product::<false>(q, matrix, vector)
}

/// Test whether a `dim x dim` matrix over R_q is invertible in every NTT slot.
pub fn is_invertible(q: u64, matrix: &[u64], dim: usize) -> bool {
    assert_eq!(matrix.len(), dim * dim * N);
    debug_assert!(matrix.iter().all(|&x| x < q));
    let plan = Plan::for_modulus(q);
    let mut ntt = matrix.to_vec();
    for poly in ntt.chunks_exact_mut(N) {
        match q {
            GOLD => plan.forward::<GOLD>(poly),
            Q1 => plan.forward::<Q1>(poly),
            Q2 => plan.forward::<Q2>(poly),
            _ => panic!("unsupported ring modulus"),
        }
        for v in poly {
            while *v >= q {
                *v -= q;
            }
        }
    }
    let mut a = vec![0u64; dim * dim];
    for slot in 0..N {
        for r in 0..dim {
            for c in 0..dim {
                a[r * dim + c] = ntt[(r * dim + c) * N + slot];
            }
        }
        for col in 0..dim {
            let Some(pivot) = (col..dim).find(|&r| a[r * dim + col] != 0) else {
                return false;
            };
            if pivot != col {
                for c in col..dim {
                    a.swap(col * dim + c, pivot * dim + c);
                }
            }
            let inv = pow(q, a[col * dim + col], q - 2);
            for r in col + 1..dim {
                let f = a[r * dim + col];
                if f != 0 {
                    let factor = mul(q, f, inv);
                    for c in col + 1..dim {
                        a[r * dim + c] = sub(q, a[r * dim + c], mul(q, factor, a[col * dim + c]));
                    }
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn coefficients(q: u64, mut state: u64, size: usize) -> Vec<u64> {
        (0..size)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                state % q
            })
            .collect()
    }

    #[test]
    fn wide_sums_match_modular_reduction() {
        for q in [Q1, Q2] {
            for v in [
                0,
                q as u128,
                (1u128 << 118) - 1,
                11 * (q as u128 - 1).pow(2),
            ] {
                assert_eq!(reduce57(q, v), (v % q as u128) as u64);
            }
        }
    }

    #[test]
    fn field_arithmetic_matches_wide_remainders() {
        for q in [GOLD, Q1, Q2] {
            let mut values = coefficients(q, 0x832b_77d0_f1a2_a73b, 200);
            values.extend([0, 1, q / 2, q - 2, q - 1, 1 << 32, (1 << 32) - 1]);
            for &a in &values {
                for &b in &values {
                    let (x, y, p) = (a as u128, b as u128, q as u128);
                    assert_eq!(add(q, a, b) as u128, (x + y) % p);
                    assert_eq!(sub(q, a, b) as u128, (x + p - y) % p);
                    assert_eq!(mul(q, a, b) as u128, (x * y) % p);
                }
            }
        }
    }

    #[test]
    fn lazy_products_match_wide_remainders() {
        for q in [GOLD, Q1, Q2] {
            let max = if q == GOLD { u64::MAX } else { 4 * q - 1 };
            let mut values = coefficients(max, 0x8c07_f2c9_0f4e_af13, 128);
            values.extend([0, q - 1, q, q + 1, max - 1, max]);
            for &x in &values {
                for &y in &values {
                    let reference = (x as u128 * y as u128) % q as u128;
                    assert_eq!(mul(q, x, y) as u128, reference);
                }
                for &w in &Plan::for_modulus(q).roots {
                    let t = match q {
                        GOLD => w.times::<GOLD>(x),
                        Q1 => w.times::<Q1>(x),
                        Q2 => w.times::<Q2>(x),
                        _ => unreachable!(),
                    };
                    assert!((t as u128) < 2 * q as u128);
                    assert_eq!((t % q) as u128, (x as u128 * w.root as u128) % q as u128);
                }
            }
        }
    }

    #[test]
    fn transform_matches_negacyclic_schoolbook_product() {
        for q in [GOLD, Q1, Q2] {
            let a = coefficients(q, 12345, 6 * N);
            let b = coefficients(q, 98765, 3 * N);
            let mut expected = vec![0u64; 2 * N];
            for (row, dst) in a.chunks_exact(3 * N).zip(expected.chunks_exact_mut(N)) {
                for (poly, rhs) in row.chunks_exact(N).zip(b.chunks_exact(N)) {
                    for (i, &x) in poly.iter().enumerate() {
                        for (j, &y) in rhs.iter().enumerate() {
                            let term = (x as u128 * y as u128 % q as u128) as u64;
                            let pos = (i + j) % N;
                            dst[pos] = if i + j < N {
                                add(q, dst[pos], term)
                            } else {
                                sub(q, dst[pos], term)
                            };
                        }
                    }
                }
            }
            let cached = PreparedMatrix::new(q, &a, 3);
            assert_eq!(cached.apply(&b), expected);
            assert_eq!(apply(q, &a, &b), expected);
        }
    }

    #[test]
    fn matrix_invertibility_checks_every_ntt_slot() {
        for q in [GOLD, Q1, Q2] {
            // Identity is invertible; duplicate rows are singular.
            let mut id = vec![0u64; 4 * N];
            id[0] = 1;
            id[3 * N] = 1;
            assert!(is_invertible(q, &id, 2));
            let mut singular = id.clone();
            singular[3 * N] = 0;
            assert!(!is_invertible(q, &singular, 2));

            // A single polynomial with root psi (X - psi) is non-invertible in one slot.
            let generator = if q == GOLD { 7 } else { 5 };
            let psi = pow(q, generator, (q - 1) / (2 * N as u64));
            let mut one_root = vec![0u64; N];
            one_root[0] = sub(q, 0, psi);
            one_root[1] = 1;
            assert!(!is_invertible(q, &one_root, 1));
            one_root[0] = add(q, one_root[0], 1);
            assert!(is_invertible(q, &one_root, 1));
        }
    }
}
