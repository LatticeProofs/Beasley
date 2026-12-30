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
        let reduced_lo = if lo >= GOLD { lo - GOLD } else { lo };
        add(GOLD, sub(GOLD, reduced_lo, hi >> 32), (hi & eps) * eps)
    } else {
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

struct Plan {
    roots: [u64; N],
    inverse: [u64; N],
    scale: u64,
}

impl Plan {
    fn new(q: u64) -> Self {
        let generator = if q == GOLD { 7 } else { 5 };
        let psi = pow(q, generator, (q - 1) / (2 * N as u64));
        assert_eq!(pow(q, psi, N as u64), q - 1);
        let table = |root| {
            let mut values = [0; N];
            let mut x = 1;
            for j in 0..N {
                values[j.reverse_bits() >> (usize::BITS - N.trailing_zeros())] = x;
                x = mul(q, x, root);
            }
            values
        };
        Self {
            roots: table(psi),
            inverse: table(pow(q, psi, q - 2)),
            scale: pow(q, N as u64, q - 2),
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

    // Evaluate at the odd powers of psi in bit-reversed order. Both
    // operands use the same ordering, so the product needs no permutation.
    fn forward<const Q: u64>(&self, a: &mut [u64]) {
        debug_assert_eq!(a.len(), N);
        let mut groups = 1;
        while groups < N {
            let size = N / groups;
            for (chunk, &root) in a
                .chunks_exact_mut(size)
                .zip(&self.roots[groups..2 * groups])
            {
                let (lo, hi) = chunk.split_at_mut(size / 2);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let t = mul(Q, *y, root);
                    *y = sub(Q, *x, t);
                    *x = add(Q, *x, t);
                }
            }
            groups *= 2;
        }
    }

    fn inverse<const Q: u64>(&self, a: &mut [u64]) {
        debug_assert_eq!(a.len(), N);
        let mut groups = N / 2;
        while groups > 0 {
            let size = N / groups;
            for (chunk, &root) in a
                .chunks_exact_mut(size)
                .zip(&self.inverse[groups..2 * groups])
            {
                let (lo, hi) = chunk.split_at_mut(size / 2);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let diff = sub(Q, *x, *y);
                    *x = add(Q, *x, *y);
                    *y = mul(Q, diff, root);
                }
            }
            groups /= 2;
        }
        for v in a {
            *v = mul(Q, *v, self.scale);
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
        debug_assert!(vector.iter().all(|&x| x < self.q));
        match self.q {
            GOLD => self.product::<GOLD>(vector),
            Q1 => self.product::<Q1>(vector),
            Q2 => self.product::<Q2>(vector),
            _ => unreachable!(),
        }
    }

    fn product<const Q: u64>(&self, vector: &[u64]) -> Vec<u64> {
        let plan = Plan::for_modulus(Q);
        let mut rhs = vector.to_vec();
        for x in rhs.chunks_exact_mut(N) {
            plan.forward::<Q>(x);
        }
        let mut output = vec![0; self.entries.len() / self.row_len * N];
        for (dst, row) in output
            .chunks_exact_mut(N)
            .zip(self.entries.chunks_exact(self.row_len))
        {
            for (a, b) in row.chunks_exact(N).zip(rhs.chunks_exact(N)) {
                for ((v, &x), &y) in dst.iter_mut().zip(a).zip(b) {
                    *v = add(Q, *v, mul(Q, x, y));
                }
            }
            plan.inverse::<Q>(dst);
        }
        output
    }
}

/// Compute a product directly when the matrix is used only once.
pub fn apply(q: u64, matrix: &[u64], vector: &[u64]) -> Vec<u64> {
    assert!(vector.len().is_multiple_of(N));
    PreparedMatrix::new(q, matrix, vector.len() / N).apply(vector)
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
}
