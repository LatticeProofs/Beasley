//! Goldilocks projection kernels. All operands here are public.
//! Inputs and outputs use the canonical residues 0..q-1.
use super::{plus, scale, E};

fn scalar(mat: &[u64], weights: &[E], out: &mut [E]) {
    for (row, &weight) in mat.chunks_exact(out.len()).zip(weights) {
        for (a, &v) in out.iter_mut().zip(row) {
            *a = plus(*a, scale(weight, v));
        }
    }
}

pub(super) fn batch(mat: &[u64], weights: &[E], out: &mut [E]) {
    assert_eq!(out.len().checked_mul(weights.len()), Some(mat.len()));
    if out.is_empty() {
        return;
    }

    #[cfg(target_arch = "x86_64")]
    if weights.len() <= 32
        && out.len() % 8 == 0
        && std::is_x86_feature_detected!("avx512ifma")
        && std::is_x86_feature_detected!("avx512f")
    {
        // SAFETY: exactly weights.len() rows of out.len() words, no partial SIMD group.
        return unsafe { x86::batch(mat, weights, out) };
    }
    out.fill([0; 2]);
    scalar(mat, weights, out)
}

#[cfg(any(test, not(feature = "hash-prg")))]
pub(super) fn digits(out: &mut [E], mut v: E) {
    #[cfg(target_arch = "x86_64")]
    if out.len() % 32 == 0 && std::is_x86_feature_detected!("avx512f") {
        // SAFETY: complete groups of 32 extension-field outputs.
        return unsafe { x86::digits(out, v) };
    }
    for w in out {
        *w = v;
        v = plus(v, v);
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    #[cfg(any(test, not(feature = "hash-prg")))]
    use super::super::scale;
    use super::super::{E, EPS, Q};
    use std::arch::x86_64::*;
    type V = __m512i;
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn add(lo: V, term: V) -> V {
        // term <= (2^32-1)^2. Even when lo is any u64, an overflowing sum
        // fits strictly below q after adding 2^32-1 to the wrapped result.
        let c = _mm512_add_epi64(lo, term);
        let carry = _mm512_cmplt_epu64_mask(c, lo);
        let adjust = carry | _mm512_cmpge_epu64_mask(c, _mm512_set1_epi64(Q as i64));
        _mm512_mask_add_epi64(c, adjust, c, _mm512_set1_epi64(EPS as i64))
    }

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn finish([l, m, h]: [V; 3]) -> V {
        // l + 2^52 m + 2^104 h. Carry l into m; 2^104 = -2^8
        // and 2^96 = -1 in Goldilocks. h < 32*(2^24+2*2^12),
        // so the correction subtracted here is safely below 2^38.
        let m = _mm512_add_epi64(m, _mm512_srli_epi64::<52>(l));
        let lo = _mm512_or_si512(
            _mm512_slli_epi64::<52>(m),
            _mm512_and_si512(l, _mm512_set1_epi64((1 << 52) - 1)),
        );
        let z = _mm512_srli_epi64::<12>(m);
        let neg = _mm512_add_epi64(_mm512_srli_epi64::<32>(z), _mm512_slli_epi64::<8>(h));
        let base = _mm512_sub_epi64(lo, neg);
        let eps = _mm512_set1_epi64(EPS as i64);
        let base = _mm512_mask_sub_epi64(base, _mm512_cmplt_epu64_mask(lo, neg), base, eps);
        add(base, _mm512_mul_epu32(z, eps))
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512ifma")]
    fn mac([lo, mid, hi]: [V; 3], x: V, xh: V, w: u64) -> [V; 3] {
        // Use radix 2^52. IFMA truncates inputs to their low 52 bits.
        // With <=32 terms each component accumulates without overflow.
        let y = _mm512_set1_epi64(w as i64);
        let yh = _mm512_set1_epi64((w >> 52) as i64);
        let l = _mm512_madd52lo_epu64(lo, x, y);
        let m = _mm512_madd52hi_epu64(mid, x, y);
        let m = _mm512_madd52lo_epu64(m, xh, y);
        let m = _mm512_madd52lo_epu64(m, x, yh);
        let h = _mm512_madd52hi_epu64(hi, xh, y);
        let h = _mm512_madd52hi_epu64(h, x, yh);
        let h = _mm512_madd52lo_epu64(h, xh, yh);
        [l, m, h]
    }

    #[target_feature(enable = "avx512f,avx512ifma")]
    pub(super) unsafe fn batch(mat: &[u64], weights: &[E], out: &mut [E]) {
        let stride = out.len();
        for j in (0..stride).step_by(8) {
            let mut u = [_mm512_setzero_si512(); 3];
            let mut v = u;
            for (i, &[a, b]) in weights.iter().enumerate() {
                // SAFETY: stride is a multiple of 8 and these are full rows.
                let x = unsafe { _mm512_loadu_si512(mat.as_ptr().add(i * stride + j).cast()) };
                let xh = _mm512_srli_epi64::<52>(x);
                u = mac(u, x, xh, a);
                v = mac(v, x, xh, b);
            }
            let (u, v) = (finish(u), finish(v));
            let lo = _mm512_permutex2var_epi64(u, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), v);
            let hi = _mm512_permutex2var_epi64(u, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), v);
            // SAFETY: each store spans four of the eight output pairs.
            unsafe {
                _mm512_storeu_si512(out.as_mut_ptr().add(j).cast(), lo);
                _mm512_storeu_si512(out.as_mut_ptr().add(j + 4).cast(), hi);
            }
        }
    }

    #[cfg(any(test, not(feature = "hash-prg")))]
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn digits(out: &mut [E], mut x: E) {
        for chunk in out.chunks_exact_mut(32) {
            let v = _mm512_broadcast_i32x4(_mm_set_epi64x(x[1] as i64, x[0] as i64));
            let mut left = _mm512_setr_epi64(0, 0, 1, 1, 2, 2, 3, 3);
            let mut right = _mm512_setr_epi64(64, 64, 63, 63, 62, 62, 61, 61);
            let eps = _mm512_set1_epi64(EPS as i64);
            let four = _mm512_set1_epi64(4);
            for i in 0..8 {
                let lo = _mm512_sllv_epi64(v, left);
                let hi = _mm512_srlv_epi64(v, right);
                let z = add(lo, _mm512_mul_epu32(hi, eps));
                // SAFETY: four contiguous outputs in a complete group of 32.
                unsafe {
                    _mm512_storeu_si512(chunk.as_mut_ptr().add(4 * i).cast(), z);
                }
                left = _mm512_add_epi64(left, four);
                right = _mm512_sub_epi64(right, four);
            }
            x = scale(x, 1 << 32);
        }
    }
}

// Product by a public extension-field constant. Precompute 7b once.
// Accumulate pairs of full-width products before reducing. A carry out
// of the u128 sum contributes -2^32 because 2^128 = -2^32 (mod q).
#[derive(Clone, Copy)]
struct Constant(u64, u64, u64);
impl Constant {
    #[inline]
    fn new([a, b]: E) -> Self {
        Self(a, b, super::mul(7, b))
    }

    #[inline(always)]
    fn times(self, [x, y]: E) -> E {
        #[inline(always)]
        fn combine(a: u64, x: u64, b: u64, y: u64) -> u64 {
            let (sum, carry) = (a as u128 * x as u128).overflowing_add(b as u128 * y as u128);
            super::sub(super::reduce(sum), (carry as u64) << 32)
        }
        [combine(self.0, x, self.2, y), combine(self.0, y, self.1, x)]
    }
}

pub(super) fn kernels(positive: &mut [E], negative: &mut [E], alpha: E, modulus: E) {
    use super::{minus, times, N};
    let mut powers = [[1, 0]; N];
    for i in 1..N {
        powers[i] = times(alpha, powers[i - 1]);
    }
    let alpha = Constant::new(alpha);
    let modulus = Constant::new(modulus);
    for (p, n) in positive
        .chunks_exact_mut(N)
        .zip(negative.chunks_exact_mut(N))
    {
        let mut d = [0; 2];
        // The public powers make this a parallel dot product rather than
        // a chain of dependent Horner multiplications.
        for (term, &power) in p.iter_mut().zip(&powers) {
            d = plus(d, times(*term, power));
            *term = modulus.times(*term);
        }
        for (v, &correction) in n.iter_mut().zip(p.iter().rev()) {
            *v = minus([0; 2], d);
            d = minus(alpha.times(d), correction);
        }
        for (v, &neg) in p.iter_mut().zip(n.iter()) {
            *v = minus([0; 2], neg);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{adjoint, minus, times, N, Q};
    use super::*;
    #[test]
    fn exact_multiple_powers() {
        let mut seed = 0xf35a99f6fe873704u64;
        let mut rand = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % Q
        };
        for v in [
            [0, 0],
            [Q - 1, Q - 2],
            [1 << 63, 1 << 32],
            [1, Q - 1],
            [rand(), rand()],
        ] {
            for n in [6, 20, 32, 64, 96] {
                let mut out = vec![[0; 2]; n];
                digits(&mut out, v);
                let mut expected = v;
                for value in out {
                    assert_eq!(value, expected);
                    expected = plus(expected, expected);
                }
            }
        }
    }

    #[test]
    fn projection_against_scalar() {
        let mut seed = 0x7495746bdcef32f7u64;
        let mut rand = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % Q
        };
        for nr in [1, 5, 11, 15, 25, 32, 33] {
            let mut mat: Vec<_> = (0..nr * 2 * N).map(|_| rand()).collect();
            let mut weights: Vec<_> = (0..nr).map(|_| [rand(), rand()]).collect();
            let alpha = [rand(), rand()];
            let modulus = [rand(), rand()];
            for edge in [false, true] {
                if edge {
                    mat.fill(Q - 1);
                    weights.fill([Q - 1, Q - 1]);
                }
                let mut expected = vec![[0; 2]; 2 * N];
                scalar(&mat, &weights, &mut expected);
                let mut got = vec![[0; 2]; 4 * N];
                adjoint(&mat, &weights, alpha, modulus, &mut got);
                for (i, p) in expected.chunks_exact(N).enumerate() {
                    let mut d = p
                        .iter()
                        .rev()
                        .fold([0; 2], |acc, &v| plus(times(alpha, acc), v));
                    for j in 0..N {
                        assert_eq!(got[i * N + j], d);
                        assert_eq!(got[2 * N + i * N + j], minus([0; 2], d));
                        d = minus(times(alpha, d), times(modulus, p[N - 1 - j]));
                    }
                }
            }
        }
    }
}
