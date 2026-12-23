//! Four independent GF(2^128) lanes. The public entry points retain the
//! scalar path for small or irregular inputs and unsupported machines.
use crate::mul;

#[cfg(target_arch = "x86_64")]
#[inline]
fn available() -> bool {
    std::is_x86_feature_detected!("avx512f")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("vpclmulqdq")
}

pub(super) fn fold(v: &mut Vec<u128>, x: u128) {
    #[cfg(target_arch = "x86_64")]
    if v.len() >= 8 && v.len() % 8 == 0 && available() {
        // SAFETY: all required features were checked, with complete groups of 8.
        unsafe { x86::fold(v, x) };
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

/// Constant and leading coefficient of F(z)+D(z)G(z). The incoming
/// claim determines the remaining coefficient. The middle slot is unused.
pub(super) fn wire_quadratic(f: &[u128], d: &[u128], g: &[u128]) -> [u128; 3] {
    assert_eq!(f.len(), d.len());
    assert_eq!(f.len(), g.len());
    #[cfg(target_arch = "x86_64")]
    if f.len() >= 8 && f.len() % 8 == 0 && available() {
        // SAFETY: all three slices have complete groups; features checked.
        return unsafe { x86::wire_quadratic(f, d, g) };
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
    #[cfg(target_arch = "x86_64")]
    if wire.len() >= 4 && wire.len() % 4 == 0 && available() {
        // SAFETY: wire has a whole number of groups and features are available.
        return unsafe { x86::outer(block, wire) };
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
    pub(super) unsafe fn power_rows(c: &[[u64; 2]], t: usize, table: &[u128], v: &mut Vec<u128>) {
        assert_eq!(c.len() % 4, 0);
        v.reserve(c.len());
        let offset = v.len();
        let ones = splat(1);
        for i in (0..c.len()).step_by(4) {
            // SAFETY: four consecutive public projection coordinates
            // fit in one register, and one table row contains every byte.
            unsafe {
                let raw = _mm512_loadu_si512(c.as_ptr().add(i).cast());
                let offsets = _mm512_set_epi64(1, 0, 1, 0, 1, 0, 1, 0);
                let idx = _mm512_add_epi64(
                    _mm512_set_epi64(6, 6, 4, 4, 2, 2, 0, 0),
                    _mm512_set1_epi64(t as i64),
                );
                let mut x = _mm512_permutexvar_epi64(idx, raw);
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
    // Parallel recurrence for a public vector of doubling rows. The
    // coefficient columns have already been checked for this exact pattern.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn repeated(
        c: &[[u64; 2]],
        t: usize,
        table: &[u128],
        stride: usize,
        bits: usize,
        out: &mut Vec<u128>,
    ) {
        assert!(bits == stride || bits + 1 == stride);
        assert_eq!(c.len() % (16 * stride), 0);
        // 2^(-q) in the GF128 polynomial basis, independently tested below.
        let minus_q = splat(0xbd743b0b0d76ed8129435c90f4e9340f);
        let half = _mm512_set1_epi64(0x7fffffff80000000);
        let ones = splat(1);
        let starts: Vec<_> = c.chunks_exact(stride).map(|row| row[0]).collect();
        // SAFETY: number of rows is divisible by 16, table already checked.
        let mut start = Vec::new();
        unsafe { power_rows(&starts, t, table, &mut start) };
        let signs = if bits != stride {
            let last: Vec<_> = c.chunks_exact(stride).map(|row| row[bits]).collect();
            let mut v = Vec::new();
            unsafe { power_rows(&last, t, table, &mut v) };
            v
        } else {
            Vec::new()
        };
        let offset = out.len();
        out.reserve(c.len());
        for block in (0..starts.len()).step_by(16) {
            let mut lane = [ones; 4];
            for g in 0..4 {
                // SAFETY: all 16 starting values belong to this full block.
                unsafe {
                    lane[g] = xor(
                        ones,
                        _mm512_loadu_si512(start.as_ptr().add(block + 4 * g).cast()),
                    );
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
                    let z = _mm512_set_epi64(
                        0,
                        c[i + 3 * stride][t] as i64,
                        0,
                        c[i + 2 * stride][t] as i64,
                        0,
                        c[i + stride][t] as i64,
                        0,
                        c[i][t] as i64,
                    );
                    let carry = _mm512_cmpgt_epu64_mask(z, half);
                    let a = lane[g];
                    // In characteristic two the square has no cross term.
                    let lo = _mm512_clmulepi64_epi128::<0x00>(a, a);
                    let hi = _mm512_clmulepi64_epi128::<0x11>(a, a);
                    let square = reduce(Product(lo, xor(lo, hi), hi));
                    let corr = reduce(product(square, minus_q));
                    lane[g] = _mm512_mask_mov_epi64(square, carry | (carry << 1), corr);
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

// Row patterns are optimization hints. Check every public coefficient
// before using the doubling identity. Unrecognized inputs use the original kernel.
fn doubles(c: &[[u64; 2]], t: usize, stride: usize, bits: usize) -> bool {
    const Q: u64 = 0xffff_ffff_0000_0001;
    if c.len() % (stride * 16) != 0 {
        return false;
    }
    c.chunks_exact(stride).all(|r| {
        r[..bits].windows(2).all(|x| {
            let a = x[0][t];
            a.wrapping_mul(2).wrapping_sub(Q * ((a > Q / 2) as u64)) == x[1][t]
        })
    })
}

// Only the systematic 2,560 words are doubling runs for MDS.
// Its seven extra words use the generic path along with the sign bits.
#[cfg(target_arch = "x86_64")]
const MDS_CLIENT_LEN: usize = 128 + 2567 * 64 + super::lattice::SUFFIX;
#[cfg(target_arch = "x86_64")]
const SHAKE96_CLIENT_LEN: usize = 128 + 2560 * 96 + super::lattice::SUFFIX;

pub(super) fn power_rows(c: &[[u64; 2]], t: usize, table: &[u128]) -> Option<Vec<u128>> {
    assert_eq!(table.len(), 8 * 256);
    assert!(t < 2);
    #[cfg(target_arch = "x86_64")]
    if c.len() % 4 == 0 && available() {
        // SAFETY: checked group, coordinate, table size and features.
        let mut out = Vec::with_capacity(c.len());
        // SAFETY: all segments are whole groups of four and all accepted
        // runs have a whole number of 16-row blocks. t and table are checked.
        unsafe {
            let mut segment = |input: &[[u64; 2]], stride: usize, bits: usize| {
                if bits > 0 && doubles(input, t, stride, bits) {
                    x86::repeated(input, t, table, stride, bits, &mut out);
                } else {
                    x86::power_rows(input, t, table, &mut out);
                }
            };
            match c.len() {
                MDS_CLIENT_LEN | SHAKE96_CLIENT_LEN => {
                    let m = if c.len() == MDS_CLIENT_LEN { 64 } else { 96 };
                    let n = 128 + 2560 * m;
                    segment(&c[..128], 0, 0);
                    segment(&c[128..n], m, m);
                    segment(&c[n..], 0, 0);
                }
                62464 => {
                    // k, three binding errors plus ten v errors, one u error.
                    segment(&c[..5120], 0, 0);
                    segment(&c[5120..51712], 7, 6);
                    segment(&c[51712..], 21, 20);
                }
                36352 => {
                    segment(&c[..25600], 0, 0);
                    segment(&c[25600..], 7, 6);
                }
                72192 => {
                    segment(&c[..25600], 0, 0);
                    segment(&c[25600..61440], 7, 6);
                    segment(&c[61440..], 21, 20);
                }
                _ => segment(c, 0, 0),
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
    #[cfg(target_arch = "x86_64")]
    if left.len() % 8 == 0 && available() {
        // SAFETY: lengths checked, all features detected.
        return unsafe { x86::project_leaves(left, right, base, high, beta) };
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

pub(super) fn add_scaled(target: &mut [u128], src: &[u128], lambda: u128) {
    assert_eq!(target.len(), src.len());
    let mut start = 0;
    #[cfg(target_arch = "x86_64")]
    if available() {
        // SAFETY: matching slices, all features detected.
        unsafe { x86::add_scaled(target, src, lambda) };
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
    #[cfg(target_arch = "x86_64")]
    if b.len() >= 8 && b.len() % 8 == 0 && available() {
        // SAFETY: complete groups, equal lengths, supported features.
        return unsafe { x86::pair_products(b, c) };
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
        #[cfg(target_arch = "x86_64")]
        if n >= 4 && available() {
            // SAFETY: n is a power of two; reserve the entire upper half.
            v.reserve(n);
            unsafe { x86::expand_tensor(&mut v, x) };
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

#[cfg(target_arch = "x86_64")]
#[test]
fn doubling_weight_differential() {
    if !available() {
        return;
    }
    let q = 0xffff_ffff_0000_0001u64;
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
    for n in [MDS_CLIENT_LEN, SHAKE96_CLIENT_LEN, 72192, 62464, 36352] {
        let mut c = vec![[1u64, q - 2]; n];
        let regions = if n == 62464 {
            vec![(5120, 6656, 7, 6), (51712, 512, 21, 20)]
        } else if n == 36352 {
            vec![(25600, 1536, 7, 6)]
        } else if n == 72192 {
            vec![(25600, 5120, 7, 6), (61440, 512, 21, 20)]
        } else {
            let m = if n == MDS_CLIENT_LEN { 64 } else { 96 };
            vec![(128, 2560, m, m)]
        };
        for (start, count, stride, bits) in regions {
            for (i, row) in c[start..start + count * stride]
                .chunks_exact_mut(stride)
                .enumerate()
            {
                let mut x = ((i as u64).wrapping_mul(0x9876fe25baac42f1)) % q;
                for v in &mut row[..bits] {
                    *v = [x, q - 1 - x];
                    x = ((x as u128 * 2) % (q as u128)) as u64;
                }
                for j in 1..bits {
                    row[j][1] = ((row[j - 1][1] as u128 * 2) % (q as u128)) as u64;
                }
            }
        }
        for t in 0..2 {
            let mut expected = Vec::new();
            // SAFETY: complete input, supported features and full lookup table.
            unsafe { x86::power_rows(&c, t, &table, &mut expected) };
            let actual = power_rows(&c, t, &table).unwrap();
            assert!(actual == expected);
        }
    }
}

// Evaluate BC at 0, 1, infinity, then multiply the aggregate by the
// leading affine factor. Every term is included, even padded one leaves.
pub(super) fn tree_cubic(b: &[u128], c: &[u128], w: &[u128], lo: u128, delta: u128) -> [u128; 3] {
    assert_eq!(b.len(), w.len() * 2);
    assert_eq!(c.len(), b.len());
    let products = || {
        #[cfg(target_arch = "x86_64")]
        if w.len() % 4 == 0 && available() {
            // SAFETY: group sizes, lengths, CPU features checked.
            return unsafe { x86::weighted_pairs(b, c, w) };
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

/// The two compact coordinate prefixes share their low equality
/// weights. All omitted pairs equal (1,1) at every interpolation point.
/// Their trailing equality weights sum to 1 + sum(prefix) in GF(2^128).
pub(super) fn trimmed_cubic(
    b: &[u128],
    c: &[u128],
    point: &[u128],
    lo: u128,
    delta: u128,
) -> [u128; 3] {
    let dense = 2usize << point.len();
    if b.len() == dense {
        return tree_cubic(b, c, &tensor(point, None), lo, delta);
    }
    assert_eq!(b.len(), c.len());
    assert_eq!(b.len() % 4, 0);
    let (high, low) = point.split_last().unwrap();
    let base = tensor(low, None);
    let weights = &base[..b.len() / 4];
    let tail = weights.iter().fold(1, |acc, &w| acc ^ w);
    let (bl, br) = b.split_at(b.len() / 2);
    let (cl, cr) = c.split_at(c.len() / 2);
    let a = tree_cubic(bl, cl, weights, lo, delta);
    let d = tree_cubic(br, cr, weights, lo, delta);
    let mut y = std::array::from_fn(|j| a[j] ^ mul(a[j] ^ d[j], *high));
    y[0] ^= mul(tail, lo);
    y[1] ^= mul(tail, delta);
    y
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
    for (dense, span) in [
        (131072usize, 73728usize),
        (262144, 221184),
        (524288, 303104),
    ] {
        let mut b: Vec<_> = (0..span).map(|_| next()).collect();
        let mut c: Vec<_> = (0..span).map(|_| next()).collect();
        let expand = |v: &[u128]| {
            let mut full = vec![1; dense];
            for (dst, src) in full.chunks_mut(dense / 2).zip(v.chunks_exact(span / 2)) {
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
            crate::tree::restore_columns(&mut b, &mut c, bb.len());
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
