//! Block-first Keccak sumcheck after the first three Boolean folds.
//! A row holds 25 lanes in x + 5*y order, each with 64 field elements.
//! Only the first 1600 wire weights contribute. The public block vector
//! remains separate and the caller folds it after the challenge.
#[cfg(target_arch = "aarch64")]
use super::simd::arm64;
use crate::mul;
const WIDTH: usize = 25 * 64;
static ZERO: [u128; WIDTH] = [0; WIDTH];

#[cfg(target_arch = "x86_64")]
#[inline]
fn available() -> bool {
    std::is_x86_feature_detected!("avx512f")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("vpclmulqdq")
}

// Let p be the wire contraction of chi(A(z)). p(0), p(1) and the
// coefficient at infinity determine p since its degree is at most 2.
// Return the first three monomial coefficients of w(z) p(z).
#[inline]
fn accumulate(out: &mut [u128; 3], [p0, p1, pinf]: [u128; 3], w0: u128, w1: u128) {
    let d = w0 ^ w1;
    let linear = p0 ^ p1 ^ pinf;
    out[0] ^= mul(w0, p0);
    out[1] ^= mul(d, p0) ^ mul(w0, linear);
    out[2] ^= mul(d, linear) ^ mul(w0, pinf);
}

// Per-pair quadratic projected through the fixed wire weights. Interpolation
// at the previous block challenge gives the next row value exactly; its
// value at infinity is the homogeneous quadratic evaluated on the difference.
#[inline]
pub(super) fn evaluate([p, t, r]: [u128; 3], x: u128) -> u128 {
    p ^ mul(x, p ^ t ^ r ^ mul(x, r))
}

#[inline]
pub(super) fn interpolate_pair(values: &[[u128; 3]], i: usize, x: u128, inf: u128) -> [u128; 3] {
    [
        evaluate(values[2 * i], x),
        evaluate(values.get(2 * i + 1).copied().unwrap_or([0; 3]), x),
        inf,
    ]
}

fn scalar_infinity(a: &[u128], b: &[u128], wire: &[u128]) -> u128 {
    let mut inf = 0;
    for i in 0..WIDTH {
        let base = i / 320 * 320;
        let j = base + (i + 64) % 320;
        let k = base + (i + 128) % 320;
        inf ^= mul(wire[i], mul(a[j] ^ b[j], a[k] ^ b[k]));
    }
    inf
}

pub(super) fn cached(
    rows: &[u128],
    block: &[u128],
    wire: &[u128],
    x: u128,
    values: &mut Vec<[u128; 3]>,
) -> [u128; 3] {
    assert_eq!(rows.len(), values.len() * WIDTH);
    assert!(block.len() >= values.len() && wire.len() >= WIDTH);
    let mut out = [0; 3];
    for (i, pair) in rows.chunks(2 * WIDTH).enumerate() {
        let a = &pair[..WIDTH];
        let b = pair.get(WIDTH..2 * WIDTH).unwrap_or(&ZERO);
        #[cfg(target_arch = "x86_64")]
        let inf = if available() {
            // SAFETY: the feature check and complete-row bounds precede all loads.
            unsafe { x86::infinity(a, b, wire) }
        } else {
            scalar_infinity(a, b, wire)
        };
        #[cfg(target_arch = "aarch64")]
        let inf = if arm64::available() {
            // SAFETY: NEON and PMULL are available.
            unsafe { neon_infinity(a, b, wire) }
        } else {
            scalar_infinity(a, b, wire)
        };
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        let inf = scalar_infinity(a, b, wire);
        let triple = interpolate_pair(values, i, x, inf);
        // Overwrite only after reading the two earlier rows.
        values[i] = triple;
        accumulate(
            &mut out,
            triple,
            block[2 * i],
            block.get(2 * i + 1).copied().unwrap_or(0),
        );
    }
    values.truncate(values.len().div_ceil(2));
    out
}

#[cfg(test)]
pub(super) fn cubic(rows: &[u128], block: &[u128], wire: &[u128]) -> [u128; 3] {
    tests::reference(rows, block, wire)
}

fn fold_scalar(rows: &mut [u128], x: u128) {
    for i in 0..(rows.len() / WIDTH).div_ceil(2) {
        for j in 0..WIDTH {
            let a = rows[2 * i * WIDTH + j];
            let b = rows.get((2 * i + 1) * WIDTH + j).copied().unwrap_or(0);
            rows[i * WIDTH + j] = a ^ mul(x, a ^ b);
        }
    }
}

pub(super) fn fold(rows: &mut Vec<u128>, x: u128) {
    assert_eq!(rows.len() % WIDTH, 0);
    #[cfg(target_arch = "x86_64")]
    if available() {
        // SAFETY: complete rows and a CPU supporting all the required features.
        unsafe { x86::fold(rows, x) };
    } else {
        fold_scalar(rows, x)
    }

    #[cfg(not(target_arch = "x86_64"))]
    fold_scalar(rows, x);
    rows.truncate((rows.len() / WIDTH).div_ceil(2) * WIDTH);
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon,aes")]
fn neon_infinity(a: &[u128], b: &[u128], wire: &[u128]) -> u128 {
    // Five independent PMULL accumulators, one for each chi lane.
    // Reduce the weighted sum only once, after all 1600 wires.
    let mut acc = [arm64::Product::default(); 5];
    let a = a[..WIDTH].as_chunks::<320>().0;
    let b = b[..WIDTH].as_chunks::<320>().0;
    let wire = wire[..WIDTH].as_chunks::<320>().0;
    for y in 0..5 {
        for z in 0..64 {
            let delta: [u128; 5] = std::array::from_fn(|x| a[y][64 * x + z] ^ b[y][64 * x + z]);
            for x in 0..5 {
                let p = arm64::mul(delta[(x + 1) % 5], delta[(x + 2) % 5]);
                acc[x] = arm64::sum(acc[x], arm64::product(wire[y][64 * x + z], p));
            }
        }
    }
    let left = arm64::sum(acc[0], acc[1]);
    let right = arm64::sum(acc[2], acc[3]);
    arm64::reduce(arm64::sum(arm64::sum(left, right), acc[4]))
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use std::arch::x86_64::*;
    type V = __m512i;
    // A polynomial product in four lanes, retaining low, high and
    // Karatsuba cross components until a reduced field value is needed.
    #[derive(Clone, Copy)]
    struct Product(V, V, V);
    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn xor(x: V, y: V) -> V {
        _mm512_xor_si512(x, y)
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn sum(x: Product, y: Product) -> Product {
        Product(xor(x.0, y.0), xor(x.1, y.1), xor(x.2, y.2))
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn product(a: V, b: V) -> Product {
        let ax = xor(a, _mm512_shuffle_epi32::<0x4e>(a));
        let bx = xor(b, _mm512_shuffle_epi32::<0x4e>(b));
        Product(
            _mm512_clmulepi64_epi128::<0x00>(a, b),
            _mm512_clmulepi64_epi128::<0x00>(ax, bx),
            _mm512_clmulepi64_epi128::<0x11>(a, b),
        )
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn reduce(Product(lo, cross, hi): Product) -> V {
        // x^128 = x^7 + x^2 + x + 1. First fold the coefficient of
        // x^192 into the middle, then x^128 into the low part.
        let p = _mm512_set1_epi64(0x87);
        let mid = xor(cross, xor(lo, hi));
        let mid = xor(
            mid,
            xor(
                _mm512_bslli_epi128::<8>(hi),
                _mm512_clmulepi64_epi128::<0x01>(hi, p),
            ),
        );
        xor(
            lo,
            xor(
                _mm512_bslli_epi128::<8>(mid),
                _mm512_clmulepi64_epi128::<0x01>(mid, p),
            ),
        )
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn splat(x: u128) -> V {
        _mm512_broadcast_i32x4(_mm_set_epi64x((x >> 64) as i64, x as i64))
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    fn total(p: Product) -> u128 {
        // SAFETY: four u128 values occupy one vector with no padding.
        let [a, b, c, d]: [u128; 4] = unsafe { std::mem::transmute(reduce(p)) };
        a ^ b ^ c ^ d
    }

    use super::{WIDTH, ZERO};

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn infinity(a: &[u128], b: &[u128], wire: &[u128]) -> u128 {
        let z = _mm512_setzero_si512();
        let mut acc = Product(z, z, z);
        // Each of the five chi differences feeds two adjacent products.
        // Reuse it before loading the next four positions from each lane.
        for row in (0..WIDTH).step_by(5 * 64) {
            for z in (0..64).step_by(4) {
                // SAFETY: the three slices contain complete state rows.
                // Every offset names the start of four elements in one lane.
                unsafe {
                    let delta = |lane: usize| {
                        let pos = row + 64 * lane + z;
                        xor(
                            _mm512_loadu_si512(a.as_ptr().add(pos).cast()),
                            _mm512_loadu_si512(b.as_ptr().add(pos).cast()),
                        )
                    };
                    let d = [delta(0), delta(1), delta(2), delta(3), delta(4)];
                    for lane in 0..5 {
                        let w = _mm512_loadu_si512(wire.as_ptr().add(row + 64 * lane + z).cast());
                        let p = reduce(product(d[(lane + 1) % 5], d[(lane + 2) % 5]));
                        acc = sum(acc, product(w, p));
                    }
                }
            }
        }
        total(acc)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold(rows: &mut [u128], x: u128) {
        let t = splat(x);
        let n = rows.len() / WIDTH;
        let ptr = rows.as_mut_ptr();
        for i in 0..n.div_ceil(2) {
            // SAFETY: every source is a complete row, or the zero row for
            // an unpaired last entry. Destination i never overlaps unread
            // elements: only i=0 aliases an input and both loads come first.
            unsafe {
                let a = ptr.add(2 * i * WIDTH);
                let b = if 2 * i + 1 < n {
                    a.add(WIDTH).cast_const()
                } else {
                    ZERO.as_ptr()
                };
                let dest = ptr.add(i * WIDTH);
                for j in (0..WIDTH).step_by(4) {
                    let u = _mm512_loadu_si512(a.add(j).cast());
                    let v = _mm512_loadu_si512(b.add(j).cast());
                    let w = xor(u, reduce(product(t, xor(u, v))));
                    _mm512_storeu_si512(dest.add(j).cast(), w);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent expansion of the three input polynomials and block weight
    // at each wire. This does not use evaluation/interpolation at 0 and 1.
    pub(super) fn reference(rows: &[u128], block: &[u128], wire: &[u128]) -> [u128; 3] {
        let mut v = [0; 3];
        for (i, ab) in rows.chunks(2 * WIDTH).enumerate() {
            let a = &ab[..WIDTH];
            let b = ab.get(WIDTH..2 * WIDTH).unwrap_or(&ZERO);
            let w0 = block[2 * i];
            let dw = w0 ^ block.get(2 * i + 1).copied().unwrap_or(0);
            for y in 0..5 {
                for x in 0..5 {
                    for z in 0..64 {
                        let at = |offset: usize| (y * 5 + (x + offset) % 5) * 64 + z;
                        let (i, j, k) = (at(0), at(1), at(2));
                        let db = a[j] ^ b[j];
                        let dc = a[k] ^ b[k];
                        let p = a[i] ^ a[k] ^ mul(a[j], a[k]);
                        let q = a[i] ^ b[i] ^ dc ^ mul(a[j], dc) ^ mul(db, a[k]);
                        let r = mul(db, dc);
                        let weight = mul(w0, wire[i]);
                        let delta = mul(dw, wire[i]);
                        v[0] ^= mul(weight, p);
                        v[1] ^= mul(weight, q) ^ mul(delta, p);
                        v[2] ^= mul(weight, r) ^ mul(delta, q);
                    }
                }
            }
        }
        v
    }

    #[test]
    fn dense_block_rounds() {
        let mut t = 0xaf359cbd05be83873559abdbfdu128;
        let mut next = || {
            t ^= t << 23;
            t ^= t >> 17;
            t ^= t << 26;
            t
        };
        let mut random = |n: usize| (0..n).map(|_| next()).collect::<Vec<_>>();
        let wire = random(2048);
        let mut block = random(64);
        let mut rows = random(57 * WIDTH);
        let mut values: Vec<_> = rows
            .chunks_exact(WIDTH)
            .map(|row| [reference(row, &[1, 0], &wire)[0], 0, 0])
            .collect();
        let mut last = 0;
        for n in [57, 29, 15, 8, 4, 2] {
            assert_eq!(rows.len(), n * WIDTH);
            assert_eq!(
                cached(&rows, &block, &wire, last, &mut values),
                reference(&rows, &block, &wire)
            );
            let r = random(1)[0];
            last = r;
            let mut expected = rows.clone();
            fold_scalar(&mut expected, r);
            expected.truncate(n.div_ceil(2) * WIDTH);
            fold(&mut rows, r);
            assert!(rows == expected);
            for i in 0..block.len() / 2 {
                block[i] = block[2 * i] ^ mul(r, block[2 * i] ^ block[2 * i + 1]);
            }
            block.truncate(block.len() / 2);
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn neon_infinity_matches_scalar() {
        if !arm64::available() {
            return;
        }
        let mut state = 0x95ee8a8eff788ea8ddd5da099a38a4d5u128;
        let mut draw = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 43;
            state
        };
        let rows: Vec<_> = (0..5 * WIDTH).map(|_| draw()).collect();
        let wire: Vec<_> = (0..2048).map(|_| draw()).collect();
        let a = &rows[..WIDTH];
        for b in [&rows[WIDTH..2 * WIDTH], &ZERO, a] {
            // SAFETY: NEON and PMULL were checked above.
            let actual = unsafe { neon_infinity(a, b, &wire) };
            assert_eq!(actual, scalar_infinity(a, b, &wire));
        }
    }

    #[test]
    fn virtual_row_weight() {
        let mut row = vec![0; WIDTH];
        row[0] = 1;
        let mut wire = vec![0; 2048];
        wire[0] = 1;
        assert_eq!(
            cached(&row, &[1, 2], &wire, 0, &mut vec![[1, 0, 0]]),
            [1, 2, 3]
        );
        assert_eq!(
            cached(&row, &[1], &wire, 0, &mut vec![[1, 0, 0]]),
            [1, 0, 1]
        );
        fold(&mut row, 1);
        assert!(row.iter().all(|&v| v == 0));
    }
}

/// Sumcheck a quadratic H before multiplying by this variable's public
/// affine weight. H includes the already contracted prefix of weights.
/// No inverse is needed, even when the prefix or an endpoint is zero.
#[derive(Copy, Clone)]
pub(super) enum Round {
    Selector(u128), // w(0)=1, w(1)=beta. First variable of each tree layer.
    Equality(u128), // w(z)=1+t+z. Later tree variables and Keccak blocks.
    Wire,           // w(z)=1. Keccak wires with weights inside F and D.
}

impl Round {
    // Quadratic coefficients without the public prefix. The wire kernel
    // needs only the constant and leading coefficient, so its q is unused.
    pub(super) fn message(self, prefix: u128, [p, q, s]: [u128; 3]) -> [u128; 2] {
        match self {
            Self::Selector(_) => [p ^ q ^ s, s], // H(1), H_inf
            Self::Equality(_) => [mul(prefix, q ^ s), mul(prefix, s)], // H(0)+H(1), H_inf
            Self::Wire => [p, s],                // H(0), H_inf
        }
    }

    /// The next claim equals a*claim + b*message[0] + c*message[1].
    /// Return [a,b,c,w(r)]. This affine form lets the verifier carry the
    /// two unknown, precommitted message masks through every layer.
    pub(super) fn coefficients(self, r: u128) -> [u128; 4] {
        let rr = r ^ mul(r, r);
        match self {
            Self::Selector(beta) => {
                // H(0)=claim + beta H(1).
                let w = 1 ^ mul(1 ^ beta, r);
                [mul(w, 1 ^ r), mul(w, r ^ mul(beta, 1 ^ r)), mul(w, rr), w]
            }
            Self::Equality(t) => {
                // H(0)=claim + t (H(0)+H(1)).
                let w = 1 ^ t ^ r;
                [w, mul(w, t ^ r), mul(w, rr), w]
            }
            Self::Wire => [r, 1, rr, 1],
        }
    }
}

#[test]
fn quadratic_round_consistency() {
    let mut z = 0x761cf61acff913c1bd27f997c60b63ebu128;
    let mut draw = || {
        z ^= z << 13;
        z ^= z >> 17;
        z ^= z << 43;
        z
    };
    for t in [0, 1, draw(), draw()] {
        for r in [0, 1, t, 1 ^ t, draw(), draw()] {
            for (step, prefix, w0, w1) in [
                (Round::Selector(t), 1, 1, t),
                (Round::Equality(t), 0, 1 ^ t, t),
                (Round::Equality(t), 1, 1 ^ t, t),
                (Round::Equality(t), draw(), 1 ^ t, t),
                (Round::Wire, 1, 1, 1),
            ] {
                let h = [draw(), draw(), draw()];
                let eval = |x| mul(prefix, h[0] ^ mul(x, h[1] ^ mul(x, h[2])));
                let old = mul(w0, eval(0)) ^ mul(w1, eval(1));
                let [m0, m1] = step.message(prefix, h);
                let [a, b, c, w] = step.coefficients(r);
                let [s0, s1] = [draw(), draw()];
                let next =
                    mul(old, a) ^ mul(b, m0 ^ s0) ^ mul(c, m1 ^ s1) ^ mul(b, s0) ^ mul(c, s1);
                assert_eq!(w, w0 ^ mul(r, w0 ^ w1));
                assert_eq!(next, mul(w, eval(r)));
            }
        }
    }
}
