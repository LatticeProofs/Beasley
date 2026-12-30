//! GF(2^128) on AVX-512 and ARM64 NEON. The public entry points retain the
//! scalar path for small or irregular inputs and unsupported machines.
#[cfg(test)]
use super::super::layout::TREE_COUNT;
use super::super::{
    layout::TREE_AXES,
    params::{M, RNS, T},
};
use crate::mul;
#[cfg(target_arch = "aarch64")]
use arm64::{self as native, available};
#[cfg(target_arch = "x86_64")]
use x86 as native;

#[cfg(target_arch = "x86_64")]
#[inline]
fn available() -> bool {
    std::is_x86_feature_detected!("avx512f")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("vpclmulqdq")
}

pub(super) fn fold(v: &mut Vec<u128>, x: u128) {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if v.len() >= 8 && v.len() % 8 == 0 && available() {
        // SAFETY: all required features were checked, with complete groups of 8.
        unsafe { native::fold(v, x) };
        v.truncate(v.len() / 2);
        return;
    }
    fold_scalar(v, x);
}

fn fold_scalar(v: &mut Vec<u128>, x: u128) {
    for i in 0..v.len() / 2 {
        v[i] = v[2 * i] ^ mul(v[2 * i] ^ v[2 * i + 1], x);
    }
    v.truncate(v.len() / 2);
}

/// Fold high-address pairs directly in place, treating the omitted
/// right suffix as one. The two half-slices do not overlap.
pub(super) fn fold_halves(v: &mut Vec<u128>, cut: usize, r: u128) {
    let (lo, hi) = v.split_at_mut(cut);
    assert!(hi.len() <= cut);
    let (a, tail) = lo.split_at_mut(hi.len());
    for (left, right) in [(a, hi as &[u128]), (tail, &[])] {
        let mut done = 0;
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        if left.len() >= 4 && available() {
            done = left.len() & !3;
            // SAFETY: disjoint halves, with either a matching high slice
            // or a constant one, CPU features checked and full vectors only.
            unsafe {
                if right.is_empty() {
                    native::fold_halves::<true>(&mut left[..done], &[], r)
                } else {
                    native::fold_halves::<false>(&mut left[..done], &right[..done], r)
                }
            }
        }
        for i in done..left.len() {
            left[i] ^= mul(left[i] ^ right.get(i).copied().unwrap_or(1), r);
        }
    }
    v.truncate(cut);
}

/// Evaluate a family of sibling products at zero, one and infinity
/// without transposing the full layer. Omitted high siblings equal one.
pub(super) fn half_products(
    b: &[u128],
    c: &[u128],
    hi_b: &[u128],
    hi_c: &[u128],
    weights: &[u128],
) -> [u128; 3] {
    let n = hi_b.len();
    assert_eq!(b.len(), c.len());
    assert_eq!(b.len(), weights.len());
    assert_eq!(n, hi_c.len());
    let mut result = [0; 3];
    for (lo, end) in [(0, n), (n, b.len())] {
        let mut start = lo;
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        if end - lo >= 4 && available() {
            start += (end - lo) & !3;
            let (lb, lc, w) = (&b[lo..start], &c[lo..start], &weights[lo..start]);
            // SAFETY: lengths of all nonconstant inputs match and are
            // multiples of four. The high suffix uses no data loads.
            let sums = unsafe {
                if end == n {
                    native::half_products::<false>(lb, lc, &hi_b[..start], &hi_c[..start], w)
                } else {
                    native::half_products::<true>(lb, lc, &[], &[], w)
                }
            };
            for j in 0..3 {
                result[j] ^= sums[j];
            }
        }
        for i in start..end {
            let x = hi_b.get(i).copied().unwrap_or(1);
            let y = hi_c.get(i).copied().unwrap_or(1);
            result[0] ^= mul(weights[i], mul(b[i], c[i]));
            result[1] ^= mul(weights[i], mul(x, y));
            result[2] ^= mul(weights[i], mul(x ^ b[i], y ^ c[i]));
        }
    }
    result
}

/// Constant and leading coefficient of F(z)+D(z)G(z). The incoming
/// claim determines the remaining coefficient. The middle slot is unused.
pub(super) fn wire_quadratic(f: &[u128], d: &[u128], g: &[u128]) -> [u128; 3] {
    assert_eq!(f.len(), d.len());
    assert_eq!(f.len(), g.len());
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if f.len() >= 8 && f.len() % 8 == 0 && available() {
        // SAFETY: all three slices have complete groups; features checked.
        return unsafe { native::wire_quadratic(f, d, g) };
    }
    wire_scalar(f, d, g)
}

fn wire_scalar(f: &[u128], d: &[u128], g: &[u128]) -> [u128; 3] {
    let (mut p, mut r) = (0, 0);
    for i in 0..f.len() / 2 {
        let j = 2 * i;
        p ^= f[j] ^ mul(d[j], g[j]);
        r ^= mul(d[j] ^ d[j + 1], g[j] ^ g[j + 1]);
    }
    [p, 0, r]
}

#[cfg(test)]
fn cubic_scalar(a: &[u128], b: &[u128], c: &[u128], w: &[u128], chi: bool) -> [u128; 3] {
    let mut v = [0; 3];
    for j in 0..w.len() / 2 {
        let i = 2 * j;
        let w0 = w[i];
        let dw = w0 ^ w[i + 1];
        let db = b[i] ^ b[i + 1];
        let dc = c[i] ^ c[i + 1];
        let mut p = mul(b[i], c[i]);
        let mut q = mul(b[i], dc) ^ mul(db, c[i]);
        let r = mul(db, dc);
        if chi {
            p ^= a[i] ^ c[i];
            q ^= a[i] ^ a[i + 1] ^ dc;
        }
        v[0] ^= mul(w0, p);
        v[1] ^= mul(dw, p) ^ mul(w0, q);
        v[2] ^= mul(dw, q) ^ mul(w0, r);
    }
    v
}

pub(super) fn outer(block: &[u128], wire: &[u128]) -> Vec<u128> {
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if wire.len() >= 4 && wire.len() % 4 == 0 && available() {
        // SAFETY: wire has a whole number of groups and features are available.
        return unsafe { native::outer(block, wire) };
    }
    outer_scalar(block, wire)
}

fn outer_scalar(block: &[u128], wire: &[u128]) -> Vec<u128> {
    block
        .iter()
        .flat_map(|&b| wire.iter().map(move |&w| mul(w, b)))
        .collect()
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

    #[inline]
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    unsafe fn pair(ptr: *const u128) -> (V, V) {
        // SAFETY: caller supplies 8 readable elements; no alignment needed.
        let (x, y) = unsafe {
            (
                _mm512_loadu_si512(ptr.cast()),
                _mm512_loadu_si512(ptr.add(4).cast()),
            )
        };
        let lo = _mm512_shuffle_i64x2::<0x88>(x, y);
        let hi = _mm512_shuffle_i64x2::<0xdd>(x, y);
        (lo, xor(lo, hi))
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold(v: &mut [u128], x: u128) {
        let x = splat(x);
        let p = v.as_mut_ptr();
        for i in (0..v.len()).step_by(8) {
            // SAFETY: v has complete groups of 8. Writing 4 outputs
            // after the two loads cannot clobber any future inputs.
            unsafe {
                let (a, d) = pair(p.add(i));
                let z = xor(a, reduce(product(d, x)));
                _mm512_storeu_si512(p.add(i / 2).cast(), z);
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn wire_quadratic(f: &[u128], d: &[u128], g: &[u128]) -> [u128; 3] {
        let z = _mm512_setzero_si512();
        let (mut linear, mut p, mut r) = (z, Product(z, z, z), Product(z, z, z));
        for i in (0..f.len()).step_by(8) {
            // SAFETY: equal lengths and complete groups in the wrapper.
            let ((a, _), (b, db), (c, dc)) = unsafe {
                (
                    pair(f.as_ptr().add(i)),
                    pair(d.as_ptr().add(i)),
                    pair(g.as_ptr().add(i)),
                )
            };
            linear = xor(linear, a);
            p = sum(p, product(b, c));
            r = sum(r, product(db, dc));
        }
        // SAFETY: four u128 lanes occupy exactly one register.
        let [a, b, c, d]: [u128; 4] = unsafe { std::mem::transmute(linear) };
        [total(p) ^ a ^ b ^ c ^ d, 0, total(r)]
    }
    // Three weighted products per pair, since the leading dimension
    // of a product-tree equality tensor is common to all pairs.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn weighted_pairs(b: &[u128], c: &[u128], w: &[u128]) -> [u128; 3] {
        let z = _mm512_setzero_si512();
        let mut acc = [Product(z, z, z); 3];
        for i in (0..w.len()).step_by(4) {
            // SAFETY: checked complete groups of eight inputs and four weights.
            let ((x, dx), (y, dy), weight) = unsafe {
                (
                    pair(b.as_ptr().add(2 * i)),
                    pair(c.as_ptr().add(2 * i)),
                    _mm512_loadu_si512(w.as_ptr().add(i).cast()),
                )
            };
            for (j, a, b) in [(0, x, y), (1, xor(x, dx), xor(y, dy)), (2, dx, dy)] {
                acc[j] = sum(acc[j], product(weight, reduce(product(a, b))));
            }
        }
        [total(acc[0]), total(acc[1]), total(acc[2])]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_halves<const UNIT: bool>(lo: &mut [u128], hi: &[u128], r: u128) {
        let scalar = splat(r);
        for i in (0..lo.len()).step_by(4) {
            // SAFETY: the caller provides four complete elements in lo
            // and hi, unless UNIT replaces every hi load by a public one.
            unsafe {
                let p = lo.as_mut_ptr().add(i);
                let x = _mm512_loadu_si512(p.cast());
                let y = if UNIT {
                    splat(1)
                } else {
                    _mm512_loadu_si512(hi.as_ptr().add(i).cast())
                };
                _mm512_storeu_si512(p.cast(), xor(x, reduce(product(xor(x, y), scalar))));
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn half_products<const UNIT: bool>(
        b: &[u128],
        c: &[u128],
        hi_b: &[u128],
        hi_c: &[u128],
        w: &[u128],
    ) -> [u128; 3] {
        let zero = _mm512_setzero_si512();
        let mut acc = [Product(zero, zero, zero); 3];
        let mut units = zero;
        for i in (0..w.len()).step_by(4) {
            // SAFETY: four elements in each slice at i; the two optional
            // high slices are read only in a complete, nonconstant group.
            unsafe {
                let x = _mm512_loadu_si512(b.as_ptr().add(i).cast());
                let y = _mm512_loadu_si512(c.as_ptr().add(i).cast());
                let weight = _mm512_loadu_si512(w.as_ptr().add(i).cast());
                acc[0] = sum(acc[0], product(weight, reduce(product(x, y))));
                if UNIT {
                    // (x + 1)(y + 1) = xy + 1 + x + y. The first
                    // two terms already contribute to the endpoints.
                    units = xor(units, weight);
                    acc[2] = sum(acc[2], product(weight, xor(x, y)));
                } else {
                    let p = _mm512_loadu_si512(hi_b.as_ptr().add(i).cast());
                    let q = _mm512_loadu_si512(hi_c.as_ptr().add(i).cast());
                    acc[1] = sum(acc[1], product(weight, reduce(product(p, q))));
                    acc[2] = sum(
                        acc[2],
                        product(weight, reduce(product(xor(x, p), xor(y, q)))),
                    );
                }
            }
        }
        let at_one = if UNIT {
            // SAFETY: exactly four GF(2^128) elements in a 512-bit vector.
            let [p, q, r, s]: [u128; 4] = unsafe { std::mem::transmute(units) };
            p ^ q ^ r ^ s
        } else {
            total(acc[1])
        };
        let at_zero = total(acc[0]);
        let extra = if UNIT { at_zero ^ at_one } else { 0 };
        [at_zero, at_one, total(acc[2]) ^ extra]
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn outer(block: &[u128], wire: &[u128]) -> Vec<u128> {
        let mut out = vec![0; block.len().checked_mul(wire.len()).unwrap()];
        for (row, &b) in out.chunks_exact_mut(wire.len()).zip(block) {
            let b = splat(b);
            for i in (0..wire.len()).step_by(4) {
                // SAFETY: both slices have a whole number of 4-element groups.
                unsafe {
                    let w = _mm512_loadu_si512(wire.as_ptr().add(i).cast());
                    _mm512_storeu_si512(row.as_mut_ptr().add(i).cast(), reduce(product(b, w)));
                }
            }
        }
        out
    }
    // Multiply adjacent children stored as two columns and route the
    // resulting products directly into the next level's two columns.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_products(b: &[u128], c: &[u128]) -> (Vec<u128>, Vec<u128>) {
        let n = b.len() / 2;
        let mut even = Vec::<u128>::with_capacity(n);
        let mut odd = Vec::<u128>::with_capacity(n);
        for i in (0..b.len()).step_by(8) {
            // SAFETY: equal lengths divisible by eight. Each iteration
            // consumes eight inputs and initializes four entries per output.
            unsafe {
                let x = reduce(product(
                    _mm512_loadu_si512(b.as_ptr().add(i).cast()),
                    _mm512_loadu_si512(c.as_ptr().add(i).cast()),
                ));
                let y = reduce(product(
                    _mm512_loadu_si512(b.as_ptr().add(i + 4).cast()),
                    _mm512_loadu_si512(c.as_ptr().add(i + 4).cast()),
                ));
                _mm512_storeu_si512(
                    even.as_mut_ptr().add(i / 2).cast(),
                    _mm512_shuffle_i64x2::<0x88>(x, y),
                );
                _mm512_storeu_si512(
                    odd.as_mut_ptr().add(i / 2).cast(),
                    _mm512_shuffle_i64x2::<0xdd>(x, y),
                );
            }
        }
        // SAFETY: each of the n elements of both columns was initialized.
        unsafe {
            even.set_len(n);
            odd.set_len(n);
        }
        (even, odd)
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn expand_tensor(v: &mut Vec<u128>, x: u128) {
        let n = v.len();
        let x = splat(x);
        let p = v.as_mut_ptr();
        for i in (0..n).step_by(4) {
            // SAFETY: n is divisible by four. The caller reserves 2*n
            // entries and the two output ranges do not overlap.
            unsafe {
                let a = _mm512_loadu_si512(p.add(i).cast());
                let b = reduce(product(a, x));
                _mm512_storeu_si512(p.add(i).cast(), xor(a, b));
                _mm512_storeu_si512(p.add(n + i).cast(), b);
            }
        }
        // SAFETY: all entries of the new upper half were written above.
        unsafe {
            v.set_len(2 * n);
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn project_leaves(
        left: &mut [u128],
        right: &[u128],
        base: &[u128],
        high: u128,
        beta: u128,
    ) {
        let high = splat(high);
        let beta = splat(beta);
        for i in (0..left.len()).step_by(8) {
            // SAFETY: checked groups of 8 data weights and 4 base entries.
            unsafe {
                let w = _mm512_loadu_si512(base.as_ptr().add(i / 2).cast());
                let a = _mm512_loadu_si512(left.as_ptr().add(i).cast());
                let b = _mm512_loadu_si512(left.as_ptr().add(i + 4).cast());
                let c = _mm512_loadu_si512(right.as_ptr().add(i).cast());
                let d = _mm512_loadu_si512(right.as_ptr().add(i + 4).cast());
                let odd = reduce(product(w, beta));
                let lo =
                    _mm512_permutex2var_epi64(w, _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0), odd);
                let hi =
                    _mm512_permutex2var_epi64(w, _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4), odd);
                let v = xor(a, reduce(product(xor(a, c), high)));
                let u = xor(b, reduce(product(xor(b, d), high)));
                _mm512_storeu_si512(left.as_mut_ptr().add(i).cast(), reduce(product(v, lo)));
                _mm512_storeu_si512(left.as_mut_ptr().add(i + 4).cast(), reduce(product(u, hi)));
            }
        }
    }

    /// Combine all three extension coordinates in one unreduced sum.
    /// The field product is linear in each argument, so only the sum
    /// needs reducing before multiplication by the pair weights.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn project_three(
        a: &mut [u128],
        b: &[u128],
        c: &[u128],
        base: &[u128],
        scalars: [u128; 3],
        beta: u128,
    ) {
        let [sx, sy, sz] = scalars.map(|s| splat(s));
        let beta = splat(beta);
        for i in (0..a.len()).step_by(8) {
            // SAFETY: checked groups of eight coordinates, four base entries.
            unsafe {
                let w = _mm512_loadu_si512(base.as_ptr().add(i / 2).cast());
                let odd = reduce(product(w, beta));
                let lo =
                    _mm512_permutex2var_epi64(w, _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0), odd);
                let hi =
                    _mm512_permutex2var_epi64(w, _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4), odd);
                for (pos, weight) in [(i, lo), (i + 4, hi)] {
                    let x = _mm512_loadu_si512(a.as_ptr().add(pos).cast());
                    let y = _mm512_loadu_si512(b.as_ptr().add(pos).cast());
                    let z = _mm512_loadu_si512(c.as_ptr().add(pos).cast());
                    let folded = reduce(sum(product(x, sx), sum(product(y, sy), product(z, sz))));
                    _mm512_storeu_si512(
                        a.as_mut_ptr().add(pos).cast(),
                        reduce(product(folded, weight)),
                    );
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn add_scaled(target: &mut [u128], src: &[u128], lambda: u128) {
        let lambda = splat(lambda);
        for i in (0..target.len() / 4 * 4).step_by(4) {
            // SAFETY: matching slices and whole four-element groups.
            unsafe {
                let a = _mm512_loadu_si512(target.as_ptr().add(i).cast());
                let b = _mm512_loadu_si512(src.as_ptr().add(i).cast());
                _mm512_storeu_si512(
                    target.as_mut_ptr().add(i).cast(),
                    xor(a, reduce(product(b, lambda))),
                );
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn power_rows(c: &[u64], table: &[u128], v: &mut Vec<u128>) {
        assert_eq!(c.len() % 4, 0);
        v.reserve(c.len());
        let offset = v.len();
        let ones = splat(1);
        for i in (0..c.len()).step_by(4) {
            // SAFETY: four consecutive public projection coordinates
            // fit in one register, and one table row contains every byte.
            unsafe {
                let raw = _mm512_castsi256_si512(_mm256_loadu_si256(c.as_ptr().add(i).cast()));
                let offsets = _mm512_set_epi64(1, 0, 1, 0, 1, 0, 1, 0);
                let mut x = _mm512_permutexvar_epi64(_mm512_set_epi64(3, 3, 2, 2, 1, 1, 0, 0), raw);
                let mut chunk = [_mm512_setzero_si512(); 8];
                for k in 0..8 {
                    let b = _mm512_and_si512(x, _mm512_set1_epi64(255));
                    let index = _mm512_add_epi64(_mm512_slli_epi64::<1>(b), offsets);
                    chunk[k] =
                        _mm512_i64gather_epi64::<8>(index, table.as_ptr().add(k * 256).cast());
                    x = _mm512_srli_epi64::<8>(x);
                }
                let p0 = reduce(product(chunk[0], chunk[1]));
                let p1 = reduce(product(chunk[2], chunk[3]));
                let p2 = reduce(product(chunk[4], chunk[5]));
                let p3 = reduce(product(chunk[6], chunk[7]));
                let q0 = reduce(product(p0, p1));
                let q1 = reduce(product(p2, p3));
                _mm512_storeu_si512(
                    v.as_mut_ptr().add(offset + i).cast(),
                    xor(ones, reduce(product(q0, q1))),
                );
            }
        }
        // SAFETY: all output elements were written in groups of four.
        unsafe {
            v.set_len(offset + c.len());
        }
    }
    /// Check every doubling relation before entering the recurrence.
    /// Overlap the last full vector with its predecessor on odd widths.
    #[target_feature(enable = "avx512f")]
    pub(super) unsafe fn doubles(c: &[u64], q: u64, stride: usize, bits: usize) -> bool {
        assert!(bits >= 9 && bits <= stride);
        let half = _mm512_set1_epi64((q / 2) as i64);
        let modulus = _mm512_set1_epi64(q as i64);
        for row in c.chunks_exact(stride) {
            let mut start = 0;
            loop {
                // SAFETY: 0 <= start <= bits - 9. Both reads end at or
                // before the final bit of the current row.
                let (a, b) = unsafe {
                    (
                        _mm512_loadu_si512(row.as_ptr().add(start).cast()),
                        _mm512_loadu_si512(row.as_ptr().add(start + 1).cast()),
                    )
                };
                let overflow = _mm512_cmpgt_epu64_mask(a, half);
                let twice = _mm512_add_epi64(a, a);
                let reduced = _mm512_mask_sub_epi64(twice, overflow, twice, modulus);
                if _mm512_cmpneq_epi64_mask(reduced, b) != 0 {
                    return false;
                }
                if start == bits - 9 {
                    break;
                }
                start = (start + 8).min(bits - 9);
            }
        }
        true
    }

    // Parallel recurrence for a public vector of doubling rows. The
    // coefficient columns have already been checked for this exact pattern.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn repeated(
        c: &[u64],
        q: u64,
        neg_power: u128,
        table: &[u128],
        stride: usize,
        bits: usize,
        out: &mut Vec<u128>,
    ) {
        assert!(bits == stride || bits + 1 == stride);
        assert_eq!(c.len() % (16 * stride), 0);
        // 2^(-q) in the GF128 polynomial basis, independently tested below.
        let minus_q = splat(neg_power);
        let half = _mm512_set1_epi64((q / 2) as i64);
        let modulus = _mm512_set1_epi64(q as i64);
        let ones = splat(1);
        let starts: Vec<_> = c.chunks_exact(stride).map(|row| row[0]).collect();
        // SAFETY: number of rows is divisible by 16, table already checked.
        let mut start = Vec::new();
        unsafe { power_rows(&starts, table, &mut start) };
        let signs = if bits != stride {
            let last: Vec<_> = c.chunks_exact(stride).map(|row| row[bits]).collect();
            let mut v = Vec::new();
            unsafe { power_rows(&last, table, &mut v) };
            v
        } else {
            Vec::new()
        };
        let offset = out.len();
        out.reserve(c.len());
        for block in (0..starts.len()).step_by(16) {
            let mut lane = [ones; 4];
            let mut exponents = [_mm512_setzero_si512(); 4];
            for g in 0..4 {
                // SAFETY: all 16 starting values belong to this full block.
                unsafe {
                    let pos = block + 4 * g;
                    lane[g] = xor(ones, _mm512_loadu_si512(start.as_ptr().add(pos).cast()));
                    // Each exponent controls both 64-bit halves of one
                    // field element. Keep it in registers for the row.
                    let raw =
                        _mm512_castsi256_si512(_mm256_loadu_si256(starts.as_ptr().add(pos).cast()));
                    exponents[g] =
                        _mm512_permutexvar_epi64(_mm512_set_epi64(3, 3, 2, 2, 1, 1, 0, 0), raw);
                }
            }
            for bit in 0..bits {
                for g in 0..4 {
                    // SAFETY: a vector is four complete 128-bit field values.
                    let vals: [u128; 4] = unsafe { std::mem::transmute(xor(ones, lane[g])) };
                    let i = (block + 4 * g) * stride + bit;
                    for j in 0..4 {
                        // SAFETY: all row positions are inside the reserved output.
                        unsafe {
                            out.as_mut_ptr().add(offset + i + j * stride).write(vals[j]);
                        }
                    }
                    if bit + 1 == bits {
                        continue;
                    }
                    // The caller checked the entire doubling run. Advance
                    // the public exponents locally instead of reloading
                    // four strided words for every bit.
                    let z = exponents[g];
                    let carry = _mm512_cmpgt_epu64_mask(z, half);
                    let twice = _mm512_add_epi64(z, z);
                    exponents[g] = _mm512_mask_sub_epi64(twice, carry, twice, modulus);
                    let a = lane[g];
                    // In characteristic two the square has no cross term.
                    let lo = _mm512_clmulepi64_epi128::<0x00>(a, a);
                    let hi = _mm512_clmulepi64_epi128::<0x11>(a, a);
                    let square = reduce(Product(lo, xor(lo, hi), hi));
                    let corr = reduce(product(square, minus_q));
                    lane[g] = _mm512_mask_mov_epi64(square, carry, corr);
                }
            }
        }
        for (i, val) in signs.into_iter().enumerate() {
            // SAFETY: these are exactly the remaining sign coordinates.
            unsafe {
                out.as_mut_ptr().add(offset + i * stride + bits).write(val);
            }
        }
        // SAFETY: all rows are complete. Each row has either only
        // doubling bits, or those bits followed by one sign.
        unsafe {
            out.set_len(offset + c.len());
        }
    }
}

// The NEON representation is one field element per vector. The three
// Karatsuba products stay in registers across a dot product. Only the
// final sum needs reduction by x^128 + x^7 + x^2 + x + 1.
#[cfg(target_arch = "aarch64")]
pub(super) mod arm64 {
    use std::arch::aarch64::*;
    type V = uint64x2_t;

    #[inline]
    pub(in super::super) fn available() -> bool {
        cfg!(target_endian = "little")
            && std::arch::is_aarch64_feature_detected!("neon")
            && std::arch::is_aarch64_feature_detected!("aes")
    }

    #[inline(always)]
    fn lanes(x: u128) -> V {
        // SAFETY: both representations have 128 initialized bits.
        unsafe { std::mem::transmute(x) }
    }

    #[inline(always)]
    fn word(x: V) -> u128 {
        // SAFETY: inverse of the conversion above.
        unsafe { std::mem::transmute(x) }
    }

    #[derive(Clone, Copy)]
    pub(in super::super) struct Product(V, V, V);
    impl Default for Product {
        #[inline]
        fn default() -> Self {
            Self(lanes(0), lanes(0), lanes(0))
        }
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn low(a: V, b: V) -> V {
        lanes(vmull_p64(vgetq_lane_u64::<0>(a), vgetq_lane_u64::<0>(b)))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn high(a: V, b: V) -> V {
        lanes(vmull_high_p64(
            vreinterpretq_p64_u64(a),
            vreinterpretq_p64_u64(b),
        ))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    pub(in super::super) fn product(a: u128, b: u128) -> Product {
        let (a, b) = (lanes(a), lanes(b));
        let ax = veorq_u64(a, vextq_u64::<1>(a, a));
        let bx = veorq_u64(b, vextq_u64::<1>(b, b));
        Product(low(a, b), low(ax, bx), high(a, b))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    pub(in super::super) fn sum(a: Product, b: Product) -> Product {
        Product(
            veorq_u64(a.0, b.0),
            veorq_u64(a.1, b.1),
            veorq_u64(a.2, b.2),
        )
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn fold_high(lo: V, hi: V) -> V {
        // hi * x^64: the low half moves to the upper lane and the
        // high half is reduced by the low part of the field polynomial.
        let top = high(hi, vdupq_n_u64(0x87));
        veorq_u64(veorq_u64(lo, vextq_u64::<1>(lanes(0), hi)), top)
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    pub(in super::super) fn reduce(Product(lo, cross, hi): Product) -> u128 {
        let middle = veorq_u64(cross, veorq_u64(lo, hi));
        word(fold_high(lo, fold_high(middle, hi)))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    pub(in super::super) fn mul(a: u128, b: u128) -> u128 {
        reduce(product(a, b))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn square(a: u128) -> u128 {
        let x = lanes(a);
        word(fold_high(low(x, x), fold_high(lanes(0), high(x, x))))
    }

    #[test]
    fn pmull_matches_binary_field() {
        if !available() {
            return;
        }
        let mut s = 0x012de7fc4598b69cf2b1adf38357b257u128;
        let mut next = || {
            s ^= s << 13;
            s ^= s >> 17;
            s ^= s << 43;
            s
        };
        let mut expected = 0;
        let mut accumulated = Product::default();
        for i in 0..1024 {
            let x = match i {
                0 => 0,
                1 => 1,
                2 => u128::MAX,
                3 => 1 << 127,
                _ => next(),
            };
            let y = next();
            // SAFETY: CPU features checked above.
            unsafe {
                assert_eq!(mul(x, y), crate::mul(x, y));
                assert_eq!(square(x), crate::mul(x, x));
                expected ^= crate::mul(x, y);
                accumulated = sum(accumulated, product(x, y));
                assert_eq!(reduce(accumulated), expected);
            }
        }
    }
    #[target_feature(enable = "neon,aes")]
    pub(super) fn fold(v: &mut [u128], x: u128) {
        for i in 0..v.len() / 2 {
            let a = v[2 * i];
            v[i] = a ^ mul(a ^ v[2 * i + 1], x);
        }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn fold_halves<const UNIT: bool>(lo: &mut [u128], hi: &[u128], x: u128) {
        for (i, a) in lo.iter_mut().enumerate() {
            let b = if UNIT { 1 } else { hi[i] };
            *a ^= mul(*a ^ b, x);
        }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn wire_quadratic(f: &[u128], d: &[u128], g: &[u128]) -> [u128; 3] {
        let mut linear = 0;
        let mut p = Product::default();
        let mut r = Product::default();
        for ((a, b), c) in f
            .chunks_exact(2)
            .zip(d.chunks_exact(2))
            .zip(g.chunks_exact(2))
        {
            linear ^= a[0];
            p = sum(p, product(b[0], c[0]));
            r = sum(r, product(b[0] ^ b[1], c[0] ^ c[1]));
        }
        [reduce(p) ^ linear, 0, reduce(r)]
    }

    // The two schedules differ only in how the siblings are loaded.
    // In both cases, defer the outer products' reductions across the row.
    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn weighted<const INTERLEAVED: bool, const UNIT: bool>(
        b: &[u128],
        c: &[u128],
        hi_b: &[u128],
        hi_c: &[u128],
        w: &[u128],
    ) -> [u128; 3] {
        let mut acc = [Product::default(); 3];
        let mut units = 0;
        for (i, &weight) in w.iter().enumerate() {
            let j = if INTERLEAVED { 2 * i } else { i };
            let (x, y) = (b[j], c[j]);
            acc[0] = sum(acc[0], product(weight, mul(x, y)));
            if UNIT {
                units ^= weight;
                acc[2] = sum(acc[2], product(weight, x ^ y));
            } else {
                let (p, q) = if INTERLEAVED {
                    (b[j + 1], c[j + 1])
                } else {
                    (hi_b[i], hi_c[i])
                };
                acc[1] = sum(acc[1], product(weight, mul(p, q)));
                acc[2] = sum(acc[2], product(weight, mul(x ^ p, y ^ q)));
            }
        }
        let p = reduce(acc[0]);
        let r = reduce(acc[2]);
        if UNIT {
            // (x+1)(y+1) = xy + 1 + x + y.
            [p, units, p ^ units ^ r]
        } else {
            [p, reduce(acc[1]), r]
        }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn weighted_pairs(b: &[u128], c: &[u128], w: &[u128]) -> [u128; 3] {
        weighted::<true, false>(b, c, &[], &[], w)
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn half_products<const UNIT: bool>(
        b: &[u128],
        c: &[u128],
        hi_b: &[u128],
        hi_c: &[u128],
        w: &[u128],
    ) -> [u128; 3] {
        weighted::<false, UNIT>(b, c, hi_b, hi_c, w)
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn outer(block: &[u128], wire: &[u128]) -> Vec<u128> {
        let mut out = Vec::with_capacity(block.len().checked_mul(wire.len()).unwrap());
        for &x in block {
            for &y in wire {
                out.push(mul(x, y));
            }
        }
        out
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn pair_products(b: &[u128], c: &[u128]) -> (Vec<u128>, Vec<u128>) {
        let mut left = Vec::with_capacity(b.len() / 2);
        let mut right = Vec::with_capacity(b.len() / 2);
        for (x, y) in b.chunks_exact(2).zip(c.chunks_exact(2)) {
            left.push(mul(x[0], y[0]));
            right.push(mul(x[1], y[1]));
        }
        (left, right)
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn expand_tensor(v: &mut Vec<u128>, x: u128) {
        let n = v.len();
        v.reserve(n);
        let p = v.as_mut_ptr();
        for i in 0..n {
            // SAFETY: there are n initialized entries and n reserved entries.
            unsafe {
                let a = *p.add(i);
                let b = mul(a, x);
                *p.add(i) = a ^ b;
                p.add(i + n).write(b);
            }
        }
        // SAFETY: the entire upper half was initialized above.
        unsafe { v.set_len(2 * n) }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn project_leaves(
        a: &mut [u128],
        b: &[u128],
        base: &[u128],
        high: u128,
        beta: u128,
    ) {
        for ((x, y), &w) in a.chunks_exact_mut(2).zip(b.chunks_exact(2)).zip(base) {
            let odd = mul(w, beta);
            x[0] = mul(w, x[0] ^ mul(x[0] ^ y[0], high));
            x[1] = mul(odd, x[1] ^ mul(x[1] ^ y[1], high));
        }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn project_three(
        a: &mut [u128],
        b: &[u128],
        c: &[u128],
        base: &[u128],
        scalars: [u128; 3],
        beta: u128,
    ) {
        let [sx, sy, sz] = scalars;
        for (((x, y), z), &w) in a
            .chunks_exact_mut(2)
            .zip(b.chunks_exact(2))
            .zip(c.chunks_exact(2))
            .zip(base)
        {
            let weights = [w, mul(w, beta)];
            for i in 0..2 {
                let v = sum(product(x[i], sx), sum(product(y[i], sy), product(z[i], sz)));
                x[i] = mul(reduce(v), weights[i]);
            }
        }
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn add_scaled(target: &mut [u128], src: &[u128], lambda: u128) {
        let n = target.len() & !3;
        for (x, &y) in target[..n].iter_mut().zip(src) {
            *x ^= mul(y, lambda);
        }
    }

    // Independent lookups in the public fixed-base table feed a balanced
    // product tree. The lookup indices are public projection coefficients.
    #[inline]
    #[target_feature(enable = "neon,aes")]
    fn fixed_power(x: u64, table: &[u128]) -> u128 {
        let b = x.to_le_bytes();
        let values: [u128; 8] = std::array::from_fn(|i| table[i * 256 + b[i] as usize]);
        let a = mul(values[0], values[1]);
        let b = mul(values[2], values[3]);
        let c = mul(values[4], values[5]);
        let d = mul(values[6], values[7]);
        mul(mul(a, b), mul(c, d))
    }

    #[target_feature(enable = "neon,aes")]
    pub(super) fn power_rows(c: &[u64], table: &[u128], out: &mut Vec<u128>) {
        out.reserve(c.len());
        for &v in c {
            out.push(1 ^ fixed_power(v, table));
        }
    }

    #[target_feature(enable = "neon")]
    pub(super) fn doubles(c: &[u64], q: u64, stride: usize, bits: usize) -> bool {
        assert!(bits >= 3 && bits <= stride);
        let half = vdupq_n_u64(q / 2);
        let modulus = vdupq_n_u64(q);
        for row in c.chunks_exact(stride) {
            let mut ok = vdupq_n_u64(u64::MAX);
            let mut start = 0;
            loop {
                // SAFETY: both two-word loads lie in the checked row.
                let (a, b) = unsafe {
                    (
                        vld1q_u64(row.as_ptr().add(start)),
                        vld1q_u64(row.as_ptr().add(start + 1)),
                    )
                };
                let corr = vandq_u64(vcgtq_u64(a, half), modulus);
                let twice = vsubq_u64(vaddq_u64(a, a), corr);
                ok = vandq_u64(ok, vceqq_u64(twice, b));
                if start == bits - 3 {
                    break;
                }
                start = (start + 2).min(bits - 3);
            }
            if word(ok) != u128::MAX {
                return false;
            }
        }
        true
    }

    // Four rows are interleaved so independent PMULL instructions can
    // run while the preceding row's reduction is still in flight.
    #[target_feature(enable = "neon,aes")]
    pub(super) fn repeated(
        c: &[u64],
        q: u64,
        neg_power: u128,
        table: &[u128],
        stride: usize,
        bits: usize,
        out: &mut Vec<u128>,
    ) {
        assert!(bits > 0 && (stride == bits || stride == bits + 1));
        assert_eq!(c.len() % (4 * stride), 0);
        let start = out.len();
        out.reserve(c.len());
        let dst = &mut out.spare_capacity_mut()[..c.len()];
        for (rows, dst) in c
            .chunks_exact(4 * stride)
            .zip(dst.chunks_exact_mut(4 * stride))
        {
            let mut lane = [0; 4];
            for j in 0..4 {
                lane[j] = fixed_power(rows[j * stride], table);
                if bits != stride {
                    let sign = j * stride + bits;
                    dst[sign].write(fixed_power(rows[sign], table) ^ 1);
                }
            }
            for bit in 0..bits - 1 {
                for j in 0..4 {
                    let pos = j * stride + bit;
                    dst[pos].write(lane[j] ^ 1);
                    let sq = square(lane[j]);
                    let corr = mul(sq, neg_power);
                    let carry = vcgtq_u64(vdupq_n_u64(rows[pos]), vdupq_n_u64(q / 2));
                    lane[j] = word(vbslq_u64(carry, lanes(corr), lanes(sq)));
                }
            }
            for j in 0..4 {
                dst[j * stride + bits - 1].write(lane[j] ^ 1);
            }
        }
        // SAFETY: complete groups of four rows, with all power entries
        // and the optional sign position initialized exactly once.
        unsafe { out.set_len(start + c.len()) }
    }
}

// A checked doubling run may use squarings plus the modulus-specific
// correction. All other entries take the generic fixed-base table path.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
fn doubles(c: &[u64], q: u64, stride: usize, bits: usize) -> bool {
    if c.len() % (stride * 16) != 0 {
        return false;
    }
    if bits >= 9 && available() {
        // SAFETY: feature detected, all rows are complete, and the
        // kernel checks the width against the row length before loads.
        return unsafe { native::doubles(c, q, stride, bits) };
    }
    c.chunks_exact(stride).all(|r| {
        r[..bits].windows(2).all(|x| {
            x[0].wrapping_mul(2)
                .wrapping_sub(q * ((x[0] > q / 2) as u64))
                == x[1]
        })
    })
}

pub(super) fn power_rows(c: &[u64], table: &[u128], q: u64, neg_power: u128) -> Option<Vec<u128>> {
    assert_eq!(table.len(), 8 * 256);
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if c.len() % 4 == 0 && available() {
        let mut out = Vec::with_capacity(c.len());
        let width = if RNS { 57 } else { 64 };
        let input = M * 512 * width;
        let offset = if q == super::super::params::QS[0] {
            128
        } else {
            0
        };
        let noise_bits = if RNS { 40 } else { 24 };
        let noise = (M * 2 * 8 + noise_bits) * 512;
        // SAFETY: all segments below contain a multiple of four entries.
        // Only complete groups of 16 rows use the fast doubling path.
        unsafe {
            let mut segment = |input: &[u64], stride: usize, bits: usize| {
                if bits > 0 && doubles(input, q, stride, bits) {
                    native::repeated(input, q, neg_power, table, stride, bits, &mut out);
                } else {
                    native::power_rows(input, table, &mut out);
                }
            };
            if c.len() >= offset + input {
                segment(&c[..offset], 0, 0);
                segment(&c[offset..offset + input], width, width);
                segment(&c[offset + input..], 0, 0);
            } else if c.len() >= noise {
                let (a, v) = c.split_at(c.len() - noise);
                let (b, d) = v.split_at(M * 2 * 8 * 512);
                segment(a, 0, 0);
                segment(b, 8, 7);
                segment(d, noise_bits, noise_bits - 1);
            } else {
                segment(c, 0, 0);
            }
        }
        return Some(out);
    }
    None
}

pub(super) fn project_leaves(
    left: &mut [u128],
    right: &[u128],
    base: &[u128],
    high: u128,
    beta: u128,
) {
    assert_eq!(left.len(), right.len());
    assert!(base.len() >= left.len().div_ceil(2));
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if left.len() % 8 == 0 && available() {
        // SAFETY: lengths checked, all features detected.
        return unsafe { native::project_leaves(left, right, base, high, beta) };
    }
    for i in 0..left.len() {
        let w = if i % 2 == 0 {
            base[i / 2]
        } else {
            mul(base[i / 2], beta)
        };
        left[i] = mul(w, left[i] ^ mul(left[i] ^ right[i], high));
    }
}

pub(super) fn project_three(
    a: &mut [u128],
    b: &[u128],
    c: &[u128],
    base: &[u128],
    scalars: [u128; 3],
    beta: u128,
) {
    assert_eq!(a.len(), b.len());
    assert_eq!(a.len(), c.len());
    assert!(base.len() >= a.len().div_ceil(2));
    let mut start = 0;
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if available() {
        start = a.len() & !7;
        // SAFETY: checked lengths, full groups, and required CPU features.
        unsafe { native::project_three(&mut a[..start], b, c, base, scalars, beta) };
    }
    for i in start..a.len() {
        let sum = mul(a[i], scalars[0]) ^ mul(b[i], scalars[1]) ^ mul(c[i], scalars[2]);
        let w = if i % 2 == 0 {
            base[i / 2]
        } else {
            mul(base[i / 2], beta)
        };
        a[i] = mul(w, sum);
    }
}

#[test]
fn fused_rns_projection_matches_separate_coordinates() {
    for n in [1, 4, 7, 8, 9, 15, 16, 33, 57, 1024, 65537] {
        let mut seed = 0x9d7f993e69f09b3ec42717321bfa86bdu128;
        let mut generate = || {
            seed ^= seed << 11;
            seed ^= seed >> 13;
            seed ^= seed << 37;
            seed
        };
        let mut a = (0..n).map(|_| generate()).collect::<Vec<_>>();
        let b = (0..n).map(|_| generate()).collect::<Vec<_>>();
        let c = (0..n).map(|_| generate()).collect::<Vec<_>>();
        let base = (0..n).map(|_| generate()).collect::<Vec<_>>();
        let beta = generate();
        let scalars = [generate(), generate(), generate()];
        let mut expected = vec![0; n];
        for (column, k) in [&a, &b, &c].into_iter().zip(scalars) {
            for i in 0..n {
                let pair = if i % 2 == 0 {
                    base[i / 2]
                } else {
                    mul(beta, base[i / 2])
                };
                expected[i] ^= mul(column[i], mul(pair, k));
            }
        }
        project_three(&mut a, &b, &c, &base, scalars, beta);
        assert_eq!(a, expected);
    }
}

pub(super) fn add_scaled(target: &mut [u128], src: &[u128], lambda: u128) {
    assert_eq!(target.len(), src.len());
    let mut start = 0;
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if available() {
        // SAFETY: matching slices, all features detected.
        unsafe { native::add_scaled(target, src, lambda) };
        start = target.len() / 4 * 4;
    }
    for i in start..target.len() {
        target[i] ^= mul(src[i], lambda);
    }
}

#[test]
fn leaf_projection_and_scaled_differential() {
    for n in [0, 1, 4, 5, 8, 16, 128, 512, 2048] {
        let mut a: Vec<u128> = (0..n)
            .map(|i| (i as u128 + 5).wrapping_mul(0x6af1c749b375fc58493a5fffae921d4d))
            .collect();
        let b: Vec<_> = a.iter().rev().copied().collect();
        let base: Vec<_> = b.iter().map(|x| x.rotate_left(19)).collect();
        let (high, beta) = (0xe2ba81297aa23a45091, 0xcf7d122358324765);
        let expected: Vec<_> = (0..n)
            .map(|i| {
                let mut w = base[i / 2];
                if i % 2 == 1 {
                    w = mul(w, beta);
                }
                mul(mul(w, 1 ^ high), a[i]) ^ mul(mul(w, high), b[i])
            })
            .collect();
        project_leaves(&mut a, &b, &base, high, beta);
        assert_eq!(a, expected);
        add_scaled(&mut a, &b, high);
        for i in 0..n {
            assert_eq!(a[i], expected[i] ^ mul(b[i], high));
        }
    }
}

pub(super) fn pair_products(b: &[u128], c: &[u128]) -> (Vec<u128>, Vec<u128>) {
    assert_eq!(b.len(), c.len());
    assert_eq!(b.len() % 2, 0);
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    if b.len() >= 8 && b.len() % 8 == 0 && available() {
        // SAFETY: complete groups, equal lengths, supported features.
        return unsafe { native::pair_products(b, c) };
    }
    let mut even = Vec::with_capacity(b.len() / 2);
    let mut odd = Vec::with_capacity(b.len() / 2);
    for i in (0..b.len()).step_by(2) {
        even.push(mul(b[i], c[i]));
        odd.push(mul(b[i + 1], c[i + 1]));
    }
    (even, odd)
}

/// Tensor of the equality factors in low-bit-first order, optionally
/// prefixed by [1,beta] to avoid a separate full-width interleaving pass.
pub(super) fn tensor(point: &[u128], beta: Option<u128>) -> Vec<u128> {
    let mut v = Vec::with_capacity(1usize << (point.len() + usize::from(beta.is_some())));
    v.push(1);
    if let Some(a) = beta {
        v.push(a);
    }
    for &x in point {
        let n = v.len();
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        if n >= 4 && available() {
            // SAFETY: n is a power of two; reserve the entire upper half.
            v.reserve(n);
            unsafe { native::expand_tensor(&mut v, x) };
            continue;
        }
        for i in 0..n {
            let t = mul(v[i], x);
            v[i] ^= t;
            v.push(t);
        }
    }
    v
}

#[test]
fn tree_products_and_tensor_differential() {
    let mut seed = 0xd867f12348a3ec613f7a5c0214b00941u128;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 43;
        seed
    };
    for n in [0, 2, 4, 6, 8, 10, 16, 24, 512, 2048, 65536, 524288] {
        let b: Vec<_> = (0..n + 1).map(|_| next()).collect();
        let c: Vec<_> = (0..n + 1).map(|_| next()).collect();
        let (l, r) = pair_products(&b[1..], &c[1..]);
        assert_eq!((l.len(), r.len()), (n / 2, n / 2));
        for i in 0..n / 2 {
            assert_eq!(l[i], mul(b[2 * i + 1], c[2 * i + 1]));
            assert_eq!(r[i], mul(b[2 * i + 2], c[2 * i + 2]));
        }
    }
    for n in 0..=18 {
        let point: Vec<_> = (0..n).map(|_| next()).collect();
        let mut t = vec![1];
        for &x in &point {
            for i in 0..t.len() {
                let a = mul(t[i], x);
                t[i] ^= a;
                t.push(a);
            }
        }
        assert_eq!(tensor(&point, None), t);
        for b in [0, 1, next()] {
            let w: Vec<_> = t.iter().flat_map(|&a| [a, mul(a, b)]).collect();
            assert!(tensor(&point, Some(b)) == w);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn differential() {
        let mut t = 0x4e14faabebef2418af983cfa1421344bu128;
        let mut next = || {
            t ^= t << 23;
            t ^= t >> 17;
            t ^= t << 26;
            t
        };
        for n in [
            0, 1, 2, 3, 4, 7, 8, 9, 16, 24, 32, 64, 128, 256, 512, 2048, 8192, 65536, 524288,
        ] {
            let mut v: Vec<_> = (0..4 * n + 3).map(|_| next()).collect();
            for (i, &x) in [0, 1, 0x87, u128::MAX, 1 << 127, 1 << 64]
                .iter()
                .enumerate()
                .take(v.len())
            {
                v[i] = x;
            }
            let a = &v[1..n + 1];
            let b = &v[n + 1..2 * n + 1];
            let c = &v[2 * n + 1..3 * n + 1];
            let w = &v[3 * n + 1..4 * n + 1];
            assert_eq!(wire_quadratic(a, b, c), wire_scalar(a, b, c));
            let mut v1 = b.to_vec();
            let mut v2 = v1.clone();
            let point = next();
            fold(&mut v1, point);
            fold_scalar(&mut v2, point);
            assert!(v1 == v2);
            let blocks = &w[..n.min(3)];
            assert!(outer(blocks, c) == outer_scalar(blocks, c));
        }
    }
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[test]
fn doubling_weight_differential() {
    if !available() {
        return;
    }
    let mut table = vec![1u128; 2048];
    let mut a = 2u128;
    for row in table.chunks_exact_mut(256) {
        for i in 1..256 {
            row[i] = mul(row[i - 1], a);
        }
        for _ in 0..8 {
            a = mul(a, a);
        }
    }
    for q in super::super::params::QS {
        let mut x = 2u128;
        let mut neg_power = 1u128;
        let mut e = u128::MAX - q as u128;
        while e != 0 {
            if e & 1 == 1 {
                neg_power = mul(neg_power, x);
            }
            x = mul(x, x);
            e >>= 1;
        }
        let width = if RNS { 57 } else { 64 };
        let offset = if q == super::super::params::QS[0] {
            128
        } else {
            0
        };
        let mut c = vec![0; offset + M * 512 * width + 4];
        for (i, row) in c[offset..].chunks_exact_mut(width).enumerate() {
            let mut x = ((i as u64).wrapping_mul(0x9876fe25baac42f1)) % q;
            for value in row {
                *value = x;
                x = ((x as u128 * 2) % q as u128) as u64;
            }
        }
        let mut expected = Vec::new();
        // SAFETY: complete input, supported features and full lookup table.
        unsafe { native::power_rows(&c, &table, &mut expected) };
        assert_eq!(power_rows(&c, &table, q, neg_power).unwrap(), expected);
        for j in [1, width / 2, width - 1] {
            c[offset + j] ^= 1;
            assert!(!doubles(
                &c[offset..offset + M * 512 * width],
                q,
                width,
                width
            ));
            c[offset + j] ^= 1;
        }
        // A server column has an arbitrary key prefix, 8-bit signed
        // noise rows, and one wider signed row per ring coefficient.
        let wide = super::super::params::WIDE;
        let mut server = vec![0; super::super::params::SERVER_BITS];
        let prefix = server.len() - (16 * M + wide) * 512;
        let (key, noise) = server.split_at_mut(prefix);
        for (i, v) in key.iter_mut().enumerate() {
            *v = (i as u64).wrapping_mul(0x63a8294b4957cd4d) % q;
        }
        let (small, large) = noise.split_at_mut(16 * M * 512);
        for (part, stride) in [(small, 8), (large, wide)] {
            for (i, row) in part.chunks_exact_mut(stride).enumerate() {
                let first = match i {
                    0 => 0,
                    1 => q / 2,
                    2 => q / 2 + 1,
                    3 => q - 1,
                    _ => (i as u64).wrapping_mul(0x01cea2b44937f763) % q,
                };
                let mut a = first;
                for v in &mut row[..stride - 1] {
                    *v = a;
                    a = (2 * a as u128 % q as u128) as u64;
                }
                row[stride - 1] = ((first as u128 + q as u128 - a as u128) % q as u128) as u64;
            }
        }
        let mut expected = Vec::new();
        // SAFETY: complete four-entry groups, full table and CPU guard above.
        unsafe { native::power_rows(&server, &table, &mut expected) };
        assert_eq!(power_rows(&server, &table, q, neg_power).unwrap(), expected);
    }
}

// Evaluate BC at 0, 1, infinity, then multiply the aggregate by the
// leading affine factor. Every term is included, even padded one leaves.
pub(super) fn tree_cubic(b: &[u128], c: &[u128], w: &[u128], lo: u128, delta: u128) -> [u128; 3] {
    assert_eq!(b.len(), w.len() * 2);
    assert_eq!(c.len(), b.len());
    let products = || {
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        if w.len() % 4 == 0 && available() {
            // SAFETY: group sizes, lengths, CPU features checked.
            return unsafe { native::weighted_pairs(b, c, w) };
        }
        let mut v = [0; 3];
        for (i, &x) in w.iter().enumerate() {
            let j = 2 * i;
            v[0] ^= mul(x, mul(b[j], c[j]));
            v[1] ^= mul(x, mul(b[j + 1], c[j + 1]));
            v[2] ^= mul(x, mul(b[j] ^ b[j + 1], c[j] ^ c[j + 1]));
        }
        v
    };
    let [p, t, r] = products();
    let q = p ^ t ^ r;
    [
        mul(lo, p),
        mul(lo, q) ^ mul(delta, p),
        mul(lo, r) ^ mul(delta, q),
    ]
}

/// All live coordinates share the same padded width. The multilinear
/// extension of an all-one prefix is one; add just the live deviations.
pub(super) fn trimmed_cubic(
    b: &[u128],
    c: &[u128],
    point: &[u128],
    lo: u128,
    delta: u128,
) -> [u128; 3] {
    let dense = 2usize << point.len();
    assert_eq!(b.len(), c.len());
    let (groups, local) = if b.len() == dense {
        if point.len() <= 10 {
            return tree_cubic(b, c, &tensor(point, None), lo, delta);
        }
        (1, point.len())
    } else {
        assert_eq!(b.len() % (T * 2), 0);
        (T, point.len() - TREE_AXES)
    };
    // Reuse the low equality weights across all rows and trees.
    // Each row spans at most 1,024 sibling pairs.
    let (low, high) = point.split_at(local.min(10));
    let weights = tensor(low, None);
    let factors = tensor(high, None);
    let width = weights.len();
    let stride = 1 << (local - low.len());
    let pairs = b.len() / (2 * groups);
    let tail = if pairs % width == 0 {
        1
    } else {
        weights[..pairs % width].iter().fold(0, |sum, &x| sum ^ x)
    };
    let mut result = [lo, delta, 0];
    for group in 0..groups {
        for row in 0..pairs.div_ceil(width) {
            let n = width.min(pairs - row * width);
            let start = 2 * (group * pairs + row * width);
            let range = start..start + 2 * n;
            let mut term = tree_cubic(&b[range.clone()], &c[range], &weights[..n], lo, delta);
            let mass = if n == width { 1 } else { tail };
            term[0] ^= mul(lo, mass);
            term[1] ^= mul(delta, mass);
            let factor = factors[group * stride + row];
            for i in 0..3 {
                result[i] ^= mul(factor, term[i]);
            }
        }
    }
    result
}

#[test]
fn trimmed_rounds_match_all_unit_tails() {
    let mut z = 0xe44162839543983a1d2fe769c9677a33u128;
    let mut next = || {
        z ^= z << 13;
        z ^= z >> 17;
        z ^= z << 43;
        z
    };
    for (width, live) in [(8192usize, 4096usize), (8192, 5248), (16384, 12288)] {
        let dense = width * TREE_COUNT;
        let span = live * T;
        let mut b: Vec<_> = (0..span).map(|_| next()).collect();
        let mut c: Vec<_> = (0..span).map(|_| next()).collect();
        let expand = |v: &[u128]| {
            let mut full = vec![1; dense];
            for (dst, src) in full.chunks_mut(width).zip(v.chunks_exact(live)) {
                dst[..src.len()].copy_from_slice(src);
            }
            full
        };
        let mut bb = expand(&b);
        let mut cc = expand(&c);
        let mut point: Vec<_> = (1..dense.ilog2()).map(|_| next()).collect();
        while bb.len() > 1 {
            let (l, d) = (next(), next());
            assert_eq!(
                trimmed_cubic(&b, &c, &point, l, d),
                tree_cubic(&bb, &cc, &tensor(&point, None), l, d)
            );
            let r = next();
            fold(&mut b, r);
            fold(&mut c, r);
            fold_scalar(&mut bb, r);
            fold_scalar(&mut cc, r);
            super::super::tree::restore_columns(&mut b, &mut c, bb.len());
            point.pop();
        }
        assert_eq!((b, c), (bb, cc));
    }
}

#[test]
fn compare_tensor_cubic() {
    for n in [1, 2, 4, 16, 256, 65536] {
        let a: Vec<u128> = (0..(2 * n as u128))
            .map(|i| i.wrapping_mul(0x98235641827015077955444f38d46351))
            .collect();
        let b: Vec<u128> = a.iter().rev().copied().collect();
        let weights = &a[..n];
        for (l, d) in [(0, 1), (1, 0), (u128::MAX, 123456789)] {
            let w: Vec<u128> = weights
                .iter()
                .flat_map(|&x| [mul(l, x), mul(l ^ d, x)])
                .collect();
            assert_eq!(
                tree_cubic(&a, &b, weights, l, d),
                cubic_scalar(&[], &a, &b, &w, false)
            );
        }
    }
}
