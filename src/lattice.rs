//! Client ring equations over Z_q[X]/(X^512 + 1).
//!
//! The statement contains two 32-byte keys (ck1 then ck3) followed by
//! C_x[5], c_r[25], d_x[6]. Coefficients use canonical little-endian u64.
//! Applications must check the two seeds against the expected public key.
//!
//! Layout of binary variables, one byte per bit inside the prover:
//! x[128] | SHAKE[8*OUT] | R+ R- | rho_r+ rho_r- | rho_x+ rho_x-.
//! Every sign block is in polynomial-major order. Bits run from least
//! significant to most significant within each input or SHAKE byte.

use crate::{random, xof};

const N: usize = 512;
const Q: u64 = 0xffff_ffff_0000_0001;
const EPS: u64 = (1 << 32) - 1;
const X: usize = 128;
#[cfg(feature = "mds")]
const ROWS: usize = 5 * N;
#[cfg(feature = "mds")]
const EXTRA_WORDS: usize = 7;
const H: usize = super::keccak::OUT * 8;
// The private suffix starts with the positive and negative signs of R.
pub(super) const R_SIGN_BITS: usize = 2 * 10 * N;
pub(super) const SUFFIX: usize = R_SIGN_BITS + 2 * (30 + 11) * N;

// Both protocols reconstruct the same R1 statement. These offsets are
// bytes in ck1 || ck3 || C_x || c_r || d_x, before any transport framing.
pub(super) const RING_BYTES: usize = N * 8;
pub(super) const CK_BYTES: usize = 2 * 32;
pub(super) const CX_BYTES: usize = 5 * RING_BYTES;
pub(super) const CR_BYTES: usize = 25 * RING_BYTES;
pub(super) const DX_BYTES: usize = 6 * RING_BYTES;
pub(super) const CR_START: usize = CK_BYTES + CX_BYTES;
pub(super) const DX_START: usize = CR_START + CR_BYTES;
pub(super) const STMT_LEN: usize = DX_START + DX_BYTES;

// Relative to d_x, the first X coefficients of its last ring carry x.
// The split request keeps exactly these masks private until x is added.
pub(super) const DX_HEAD_BYTES: usize = 5 * RING_BYTES;
pub(super) const DX_INPUT_BYTES: usize = X * 8;
pub(super) const DX_INPUT_START: usize = DX_START + DX_HEAD_BYTES;
pub(super) const DX_INPUT_END: usize = DX_INPUT_START + DX_INPUT_BYTES;

const CK1: &[u8] = b"Beasley-QFRS-v1/ck1\0";
const CK3: &[u8] = b"Beasley-QFRS-v1/ck3\0";
const VR: &[u8] = b"Beasley-QFRS-v1/Vr\0";
type E = [u64; 2]; // a + bu with u^2 = 7

#[inline(always)]
fn canon(x: u64) -> u64 {
    if x >= Q {
        x - Q
    } else {
        x
    }
}
#[inline(always)]
fn add(a: u64, b: u64) -> u64 {
    let (v, c) = a.overflowing_add(b);
    canon(v.wrapping_add((c as u64) * EPS))
}
#[inline(always)]
fn sub(a: u64, b: u64) -> u64 {
    let (v, c) = a.overflowing_sub(b);
    v.wrapping_sub((c as u64) * EPS)
}
#[inline(always)]
fn reduce(x: u128) -> u64 {
    // 2^64 = 2^32 - 1 and 2^96 = -1 (mod q).
    let hi = (x >> 64) as u64;
    add(sub(canon(x as u64), hi >> 32), (hi & EPS) * EPS)
}
#[inline(always)]
fn mul(a: u64, b: u64) -> u64 {
    reduce(a as u128 * b as u128)
}
fn pow(mut x: u64, mut n: u64) -> u64 {
    let mut a = 1;
    while n != 0 {
        if n & 1 != 0 {
            a = mul(a, x);
        }
        x = mul(x, x);
        n >>= 1;
    }
    a
}
#[inline(always)]
fn plus(a: E, b: E) -> E {
    [add(a[0], b[0]), add(a[1], b[1])]
}
#[inline(always)]
fn minus(a: E, b: E) -> E {
    [sub(a[0], b[0]), sub(a[1], b[1])]
}
#[inline(always)]
fn scale(a: E, s: u64) -> E {
    [mul(a[0], s), mul(a[1], s)]
}
#[inline(always)]
fn times([a, b]: E, [c, d]: E) -> E {
    [add(mul(a, c), mul(7, mul(b, d))), add(mul(a, d), mul(b, c))]
}

#[cfg(not(feature = "mds"))]
fn map_words(shake: &[u8]) -> Vec<u64> {
    assert_eq!(shake.len(), H / 8);
    shake
        .chunks_exact(12)
        .map(|word| {
            let mut buf = [0u8; 16];
            buf[..12].copy_from_slice(word);
            reduce(u128::from_le_bytes(buf))
        })
        .collect()
}

// The systematic generator [I | C] is over Goldilocks. C[i,j] has
// denominator i-(2560+j). Batch invert its 2566 distinct denominators.
#[cfg(feature = "mds")]
fn cauchy_inverses() -> &'static [u64] {
    static TABLE: std::sync::OnceLock<Vec<u64>> = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        let mut prefix = vec![1u64; ROWS + EXTRA_WORDS];
        for i in 1..prefix.len() {
            prefix[i] = mul(prefix[i - 1], Q - i as u64);
        }
        let mut inverse = pow(*prefix.last().unwrap(), Q - 2);
        for i in (1..prefix.len()).rev() {
            prefix[i] = mul(inverse, prefix[i - 1]);
            inverse = mul(inverse, Q - i as u64);
        }
        prefix
    })
}

#[cfg(feature = "mds")]
fn map_words(shake: &[u8]) -> Vec<u64> {
    assert_eq!(shake.len(), H / 8);
    let mut z: Vec<u64> = shake
        .chunks_exact(8)
        .map(|v| canon(u64::from_le_bytes(v.try_into().unwrap())))
        .collect();
    let inv = cauchy_inverses();
    let (head, tail) = z.split_at_mut(ROWS);
    for (i, value) in head.iter_mut().enumerate() {
        for (j, &extra) in tail.iter().enumerate() {
            *value = add(*value, mul(inv[ROWS + j - i], extra));
        }
    }
    z.truncate(ROWS);
    z
}

// Compose the projection with [I | C] by applying C^T to both
// coordinates of the extension-field weights.
#[cfg(feature = "mds")]
fn mds_adjoint(weights: &[E], powers: &[E]) -> Vec<E> {
    let mut w = vec![[0, 0]; ROWS + EXTRA_WORDS];
    let inv = cauchy_inverses();
    for i in 0..ROWS {
        let coeff = times(weights[i / N], powers[i % N]);
        w[i] = coeff;
        for j in 0..EXTRA_WORDS {
            w[ROWS + j] = plus(w[ROWS + j], scale(coeff, inv[ROWS + j - i]));
        }
    }
    w
}

// Per-role, per-thread public parameter cache. At most one entry per domain.
// No unblinded input, witness, field challenge or random mask goes in here.
use std::{cell::RefCell, rc::Rc};
#[path = "local_params.rs"]
pub(crate) mod local_params;
struct PublicMatrix {
    tag: &'static [u8],
    seed: Vec<u8>,
    rows: usize,
    cols: usize,
    words: Rc<Vec<u64>>,
}
thread_local! {
    static PUBLIC: RefCell<Vec<PublicMatrix>> = const { RefCell::new(Vec::new()) };
}
fn matrix(tag: &'static [u8], seed: &[u8], rows: usize, cols: usize) -> Rc<Vec<u64>> {
    assert!(tag == CK1 || tag == CK3 || tag == server::CK2 || tag == VR);
    PUBLIC.with_borrow_mut(|entries| {
        if let Some(entry) = entries.iter().find(|e| e.tag == tag) {
            if entry.seed == seed && entry.rows == rows && entry.cols == cols {
                return entry.words.clone();
            }
        }
        let words = Rc::new(
            local_params::fetch(tag, seed, rows, cols)
                .unwrap_or_else(|| expand_matrix(tag, seed, rows, cols)),
        );
        entries.retain(|e| e.tag != tag);
        entries.push(PublicMatrix {
            tag,
            seed: seed.to_vec(),
            rows,
            cols,
            words: words.clone(),
        });
        words
    })
}
pub(super) fn prewarm(setup: &[u8; 96]) {
    matrix(CK1, &setup[..32], 6, 11);
    matrix(CK3, &setup[32..64], 25, 30);
    matrix(server::CK2, &setup[64..], 15, 20);
}

#[cfg(test)]
#[test]
fn public_matrix_cache_is_exact() {
    let a = matrix(CK1, &[17; 32], 2, 3);
    let b = matrix(CK1, &[17; 32], 2, 3);
    assert!(Rc::ptr_eq(&a, &b));
    for (tag, seed, rows, cols) in [
        (CK1, 18, 2, 3),
        (CK1, 18, 3, 2),
        (CK3, 18, 3, 2),
        (VR, 3, 5, 10),
        (VR, 9, 5, 10),
    ] {
        assert_eq!(
            matrix(tag, &[seed; 32], rows, cols).as_slice(),
            expand_matrix(tag, &[seed; 32], rows, cols)
        );
    }
}

#[path = "public_xof.rs"]
mod public_xof;
// Uniform row-major A and B. Fold the public factor 2 into the B rows
// when computing A*rho || 2*B*rho + msg. V_r^T has only five rows.
fn expand_matrix(tag: &[u8], seed: &[u8], rows: usize, cols: usize) -> Vec<u64> {
    let count = rows * cols * N;
    let input = [tag, seed].concat();
    let mut request = count + 16;
    let mut out = Vec::with_capacity(count);
    loop {
        let bytes = if tag == CK1 || tag == CK3 || tag == server::CK2 || tag == VR {
            public_xof::shake256(&input, 8 * request).unwrap_or_else(|| xof(&input, 8 * request))
        } else {
            xof(&input, 8 * request)
        };
        out.clear();
        for b in bytes.chunks_exact(8) {
            let a = u64::from_le_bytes(b.try_into().unwrap());
            if a < Q {
                out.push(if out.len() >= 5 * cols * N {
                    add(a, a)
                } else {
                    a
                });
                if out.len() == count {
                    return out;
                }
            }
        }
        // Continue the identical XOF stream even in the rare rejection tail.
        request *= 2;
    }
}

/// Pack complete bytes, least significant bit first. Each input element
/// is one binary digit from the witness, key or rounded output.
pub(super) fn pack_lsb(bits: &[u8]) -> Vec<u8> {
    assert_eq!(bits.len() % 8, 0);
    bits.chunks_exact(8)
        .map(|byte| {
            byte.iter()
                .enumerate()
                .fold(0, |v, (i, &bit)| v | (bit << i))
        })
        .collect()
}

// Sample trits uniformly. The sampler uses 00 for zero. The proof
// relation also accepts 11 because it checks the signed difference.
fn sample_signs(sizes: &[usize]) -> Vec<u8> {
    let count: usize = sizes.iter().sum();
    let mut bits = vec![0; 2 * count];
    let mut buf = random(count + 256);
    let mut offset = 0;
    let mut pos = 0;
    for &size in sizes {
        let mut j = 0;
        while j < size {
            if pos == buf.len() {
                buf = random(256);
                pos = 0;
            }
            let b = buf[pos];
            pos += 1;
            if b != 255 {
                bits[offset + j] = (b % 3 == 1) as u8;
                bits[offset + j + size] = (b % 3 == 2) as u8;
                j += 1;
            }
        }
        offset += 2 * size;
    }
    bits
}

fn signed(bits: &[u8]) -> Vec<u64> {
    let (p, n) = bits.split_at(bits.len() / 2);
    p.iter()
        .zip(n)
        .map(|(&a, &b)| sub(a as u64, b as u64))
        .collect()
}

// Reference prover uses a negacyclic NTT. The verifier below works
// directly with coefficients and does not depend on this transform.
struct Ntt {
    twist: [u64; N],
    untwist: [u64; N],
    fw: [u64; N],
    bw: [u64; N],
    rev: [usize; N],
}

impl Ntt {
    fn new() -> Self {
        let psi = pow(7, (Q - 1) / (2 * N as u64));
        let inv = pow(psi, Q - 2);
        let mut twist = [1; N];
        let mut untwist = [pow(N as u64, Q - 2); N];
        for i in 1..N {
            twist[i] = mul(twist[i - 1], psi);
            untwist[i] = mul(untwist[i - 1], inv);
        }
        let mut fw = [1; N];
        let mut bw = [1; N];
        let mut h = 1;
        while h < N {
            let a = pow(psi, (N / h) as u64);
            let b = pow(inv, (N / h) as u64);
            for i in 1..h {
                fw[h + i] = mul(fw[h + i - 1], a);
                bw[h + i] = mul(bw[h + i - 1], b);
            }
            h *= 2;
        }
        let rev = std::array::from_fn(|i| i.reverse_bits() >> (usize::BITS - N.trailing_zeros()));
        Self {
            twist,
            untwist,
            fw,
            bw,
            rev,
        }
    }
    fn transform(&self, a: &mut [u64], inverse: bool) {
        let tw = if inverse {
            &self.bw
        } else {
            for (v, &t) in a.iter_mut().zip(&self.twist) {
                *v = mul(*v, t);
            }
            &self.fw
        };
        for (i, &j) in self.rev.iter().enumerate() {
            if i < j {
                a.swap(i, j);
            }
        }
        let mut h = 1;
        while h < N {
            for pair in a.chunks_exact_mut(2 * h) {
                let (l, r) = pair.split_at_mut(h);
                for ((u, v), &w) in l.iter_mut().zip(r).zip(&tw[h..2 * h]) {
                    let b = mul(*v, w);
                    *v = sub(*u, b);
                    *u = add(*u, b);
                }
            }
            h *= 2;
        }
        if inverse {
            for (v, &t) in a.iter_mut().zip(&self.untwist) {
                *v = mul(*v, t);
            }
        }
    }
    fn apply(&self, mut mat: Vec<u64>, mut w: Vec<u64>) -> Vec<u64> {
        for a in w.chunks_exact_mut(N) {
            self.transform(a, false);
        }
        let mut out = vec![0; N * (mat.len() / w.len())];
        for (dest, row) in out.chunks_exact_mut(N).zip(mat.chunks_exact_mut(w.len())) {
            for (a, b) in row.chunks_exact_mut(N).zip(w.chunks_exact(N)) {
                self.transform(a, false);
                for ((v, &s), &t) in dest.iter_mut().zip(a.iter()).zip(b) {
                    *v = add(*v, mul(s, t));
                }
            }
            self.transform(dest, true);
        }
        out
    }
}

fn put(out: &mut Vec<u8>, a: &[u64]) {
    for &v in a {
        out.extend_from_slice(&v.to_le_bytes());
    }
}

/// Draw fresh client randomness for authenticated ck1 || ck3.
/// Return (c_r, R*A_r, private opening bits, d_0). Split mode sends c_r
/// and the input-independent fragment of d_0 during preprocessing.
/// Merged mode keeps all four values in memory until it forms the request.
/// Each invocation supplies exactly one request.
pub fn preprocess(ck: &[u8; 64]) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let mut bits = sample_signs(&[10 * N, 30 * N]);
    let ntt = Ntt::new();
    let mut cr = ntt.apply(
        matrix(CK3, &ck[32..], 25, 30).to_vec(),
        signed(&bits[R_SIGN_BITS..]),
    );
    for (v, &bit) in cr[5 * N..].iter_mut().zip(&bits[..R_SIGN_BITS]) {
        *v = add(*v, bit as u64);
    }
    let mut cr_bytes = Vec::with_capacity(CR_BYTES);
    put(&mut cr_bytes, &cr);
    // RO_r(c_r) is laid out as the transpose of the 10 by 5 matrix A_r.
    let rar = ntt.apply(
        matrix(VR, &cr_bytes, 5, 10).to_vec(),
        signed(&bits[..R_SIGN_BITS]),
    );
    let mut rar_bytes = Vec::with_capacity(CX_BYTES);
    put(&mut rar_bytes, &rar);
    let rho_x = sample_signs(&[11 * N]);
    let d = ntt.apply(matrix(CK1, &ck[..32], 6, 11).to_vec(), signed(&rho_x));
    let mut d0 = Vec::with_capacity(DX_BYTES);
    put(&mut d0, &d);
    bits.extend(rho_x);
    (cr_bytes, rar_bytes, bits, d0)
}

/// Build the full R1 statement and private suffix for either mode.
/// Split mode consumes the slot before using d_0. Merged mode supplies
/// fresh values from the same invocation.
pub fn request_online(
    x: &[u8; 16],
    shake: &[u8],
    ck: &[u8; 64],
    cr: &[u8],
    rar: &[u8],
    prebits: &[u8],
    d0: &[u8],
) -> (Vec<u8>, Vec<u8>) {
    assert_eq!(shake.len(), H / 8);
    assert_eq!(cr.len(), CR_BYTES);
    assert_eq!(rar.len(), CX_BYTES);
    assert_eq!(prebits.len(), SUFFIX);
    assert_eq!(d0.len(), DX_BYTES);
    let mut statement = Vec::with_capacity(STMT_LEN);
    statement.extend_from_slice(ck);
    for (v, value) in rar.chunks_exact(8).zip(map_words(shake)) {
        let a = u64::from_le_bytes(v.try_into().unwrap());
        debug_assert!(a < Q);
        statement.extend_from_slice(&add(a, value).to_le_bytes());
    }
    statement.extend_from_slice(cr);
    statement.extend_from_slice(d0);
    for (i, b) in statement[DX_INPUT_START..DX_INPUT_END]
        .chunks_exact_mut(8)
        .enumerate()
    {
        let a = u64::from_le_bytes(b[..].try_into().unwrap());
        let bit = ((x[i / 8] >> (i % 8)) & 1) as u64;
        b.copy_from_slice(&add(a, bit).to_le_bytes());
    }
    (statement, prebits.to_vec())
}

#[cfg(test)]
pub fn make(x: &[u8; 16], shake: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let ck: [u8; 64] = random(64).try_into().unwrap();
    let (cr, rar, prebits, d0) = preprocess(&ck);
    request_online(x, shake, &ck, &cr, &rar, &prebits, &d0)
}

#[path = "projection.rs"]
mod projection;

// Given public row weights and a signed witness block, batch all rows
// first. For each aggregated public multiplier A, obtain
// k[j] = (A X^j mod (X^N+1))(alpha) in O(N), without a private quotient.
// Grand Danois, eqs. (5)-(11). Akita, Appendix C.1, Lemma C.1.
fn adjoint(mat: &[u64], weights: &[E], alpha: E, modulus: E, dest: &mut [E]) {
    let (positive, negative) = dest.split_at_mut(dest.len() / 2);
    projection::batch(mat, weights, positive);
    projection::kernels(positive, negative, alpha, modulus);
}

/// Inputs alpha and gamma must be sampled independently after binding
/// the full public statement and the binary witness commitment.
pub fn project(statement: &[u8], alpha: E, gamma: E) -> Result<(Vec<E>, E), String> {
    if statement.len() != STMT_LEN {
        return Err("incorrect R1 statement size".into());
    }
    if alpha.into_iter().chain(gamma).any(|x| x >= Q) {
        return Err("noncanonical R1 challenge".into());
    }
    let mut weights = [[1, 0]; 36];
    for j in 1..36 {
        weights[j] = times(gamma, weights[j - 1]);
    }
    let mut powers = [[1, 0]; N];
    for j in 1..N {
        powers[j] = times(alpha, powers[j - 1]);
    }
    let modulus = plus([1, 0], times(alpha, powers[N - 1]));
    let mut target = [0, 0];
    for (row, &weight) in statement[CK_BYTES..].chunks_exact(RING_BYTES).zip(&weights) {
        let mut eval = [0, 0];
        for (word, &power) in row.chunks_exact(8).zip(&powers) {
            let a = u64::from_le_bytes(word.try_into().unwrap());
            if a >= Q {
                return Err("noncanonical R1 coefficient".into());
            }
            eval = plus(eval, scale(power, a));
        }
        target = plus(target, times(weight, eval));
    }
    let mut c = vec![[0; 2]; X + H + SUFFIX];
    // pack(x) populates the first 128 coefficients of d_x's last row.
    for (v, &a) in c[..X].iter_mut().zip(&powers) {
        *v = times(weights[35], a);
    }
    #[cfg(not(feature = "mds"))]
    // Each 96-bit SHAKE chunk maps directly to one residue.
    for (poly, &weight) in c[X..X + H].chunks_exact_mut(96 * N).zip(&weights[..5]) {
        for (digits, &a) in poly.chunks_exact_mut(96).zip(&powers) {
            projection::digits(digits, times(weight, a));
        }
    }
    #[cfg(feature = "mds")]
    for (digits, val) in c[X..X + H]
        .chunks_exact_mut(64)
        .zip(mds_adjoint(&weights[..5], &powers))
    {
        projection::digits(digits, val);
    }
    let suffix = &mut c[X + H..];
    let cr = &statement[CR_START..DX_START];
    adjoint(
        &matrix(VR, cr, 5, 10),
        &weights[..5],
        alpha,
        modulus,
        &mut suffix[..R_SIGN_BITS],
    );
    adjoint(
        &matrix(CK3, &statement[32..64], 25, 30),
        &weights[5..30],
        alpha,
        modulus,
        &mut suffix[R_SIGN_BITS..80 * N],
    );
    adjoint(
        &matrix(CK1, &statement[..32], 6, 11),
        &weights[30..],
        alpha,
        modulus,
        &mut suffix[80 * N..],
    );
    // c_r's message contains both sign blocks, so each bit has two uses.
    for (poly, &weight) in suffix[..R_SIGN_BITS]
        .chunks_exact_mut(N)
        .zip(&weights[10..30])
    {
        for (v, &power) in poly.iter_mut().zip(&powers) {
            *v = plus(*v, times(weight, power));
        }
    }
    Ok((c, target))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn goldilocks_and_negacyclic_wrap() {
        for a in [0, 1, EPS, 1 << 42, Q / 2, Q - 2, Q - 1] {
            for b in [0, 1, EPS, 1 << 42, Q / 2, Q - 2, Q - 1] {
                let (l, r, m) = (a as u128, b as u128, Q as u128);
                assert_eq!(add(a, b), ((l + r) % m) as u64);
                assert_eq!(sub(a, b), ((l + m - r) % m) as u64);
                assert_eq!(mul(a, b), ((l * r) % m) as u64);
            }
        }
        assert_eq!(reduce(1 << 96), Q - 1);
        let mut a = vec![0; N];
        a[N - 1] = 1;
        let mut b = vec![0; N];
        b[1] = 1;
        let z = Ntt::new().apply(a, b);
        assert_eq!(z[0], Q - 1);
        assert!(z[1..].iter().all(|&v| v == 0));
    }

    #[test]
    fn projection_matches_explicit_signed_convolution() {
        // Reference signed shifts, using ordinary u128 reductions. This
        // covers every wrap point independently of both the NTT and the
        // public-weight recurrence.
        let a: Vec<u64> = (0..N)
            .map(|i| Q - 1 - (7 * i * i + 13 * i) as u64)
            .collect();
        let alpha = [0x123456789abcdef0, 0x7777777777777777];
        let mut powers = vec![[1, 0]; N + 1];
        for i in 1..=N {
            powers[i] = times(powers[i - 1], alpha);
        }
        let mut out = vec![[0; 2]; 2 * N];
        adjoint(&a, &[[1, 0]], alpha, plus([1, 0], powers[N]), &mut out);
        for j in 0..N {
            for e in 0..2 {
                let mut v = 0_u128;
                for (i, &b) in a.iter().enumerate() {
                    let signed = if i + j < N { b } else { Q - b };
                    v = (v + signed as u128 * powers[(i + j) % N][e] as u128) % Q as u128;
                }
                assert_eq!(out[j][e], v as u64);
                assert_eq!(out[j + N][e], ((Q as u128 - v) % Q as u128) as u64);
            }
        }
    }

    #[test]
    fn offline_dx_matches_direct_commitment() {
        let ck = [0xb5; 64];
        let (cr, rar, signs, d0) = preprocess(&ck);
        let direct = Ntt::new().apply(
            matrix(CK1, &ck[..32], 6, 11).to_vec(),
            signed(&signs[80 * N..]),
        );
        // Private differential test only. No slot is used twice on the wire.
        for x in [[0; 16], [0xff; 16], [0xa5; 16]] {
            let (stmt, bits) = request_online(&x, &xof(&x, H / 8), &ck, &cr, &rar, &signs, &d0);
            assert_eq!(bits, signs);
            let mut expected = direct.clone();
            for i in 0..X {
                expected[5 * N + i] = add(expected[5 * N + i], ((x[i / 8] >> (i % 8)) & 1) as u64);
            }
            let mut bytes = Vec::new();
            put(&mut bytes, &expected);
            assert_eq!(&stmt[64 + 30 * N * 8..], &bytes);
        }
    }

    #[test]
    fn split_request_layout() {
        let ck = [0x58u8; 64];
        let (cr, rar, prebits, d0) = preprocess(&ck);
        assert_eq!(
            (cr.len(), rar.len(), prebits.len()),
            (102_400, 20_480, 52_224)
        );
        let x = [0x3bu8; 16];
        let shake = xof(&x, H / 8);
        let (stmt, bits) = request_online(&x, &shake, &ck, &cr, &rar, &prebits, &d0);
        assert_eq!((stmt.len(), bits.len()), (STMT_LEN, SUFFIX));
        assert_eq!(&stmt[..64], &ck);
        assert_eq!(&bits[..prebits.len()], prebits.as_slice());
        let end = 64 + rar.len();
        assert_eq!(&stmt[end..end + cr.len()], cr.as_slice());
        for ((a, h), c) in rar
            .chunks_exact(8)
            .zip(map_words(&shake))
            .zip(stmt[64..end].chunks_exact(8))
        {
            let expected =
                (u64::from_le_bytes(a.try_into().unwrap()) as u128 + h as u128) % Q as u128;
            assert_eq!(u64::from_le_bytes(c.try_into().unwrap()), expected as u64);
        }
    }

    #[test]
    #[cfg(feature = "mds")]
    fn cauchy_exact_and_transpose() {
        let inv = cauchy_inverses();
        for i in 0..ROWS {
            for j in 0..EXTRA_WORDS {
                let denominator = (Q as u128 + i as u128) - (ROWS + j) as u128;
                assert_eq!((inv[ROWS + j - i] as u128 * denominator) % Q as u128, 1);
            }
        }
        let shake = xof(&(0..16).collect::<Vec<u8>>(), H / 8);
        let h = map_words(&shake);
        // Independent hashlib and Python modular inverse.
        assert_eq!(
            [h[0], h[511], h[512], h[2559]],
            [
                2798833309490078264,
                12027582431340928660,
                17317211672908482617,
                18157726685888168184
            ]
        );
        let weights: Vec<E> = (0..5).map(|i| [i + 2, 109 + i * i]).collect();
        let powers: Vec<E> = (0..N as u64).map(|i| [i * i + 5, i + 7]).collect();
        let w = mds_adjoint(&weights, &powers);
        let lhs = h.iter().enumerate().fold([0, 0], |a, (i, &v)| {
            plus(a, scale(times(weights[i / N], powers[i % N]), v))
        });
        let rhs = w
            .iter()
            .zip(shake.chunks_exact(8))
            .fold([0, 0], |a, (&u, v)| {
                plus(a, scale(u, u64::from_le_bytes(v.try_into().unwrap()) % Q))
            });
        assert_eq!(lhs, rhs);
        let mut noncanonical = vec![0u8; H / 8];
        noncanonical[..8].copy_from_slice(&Q.to_le_bytes());
        noncanonical[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(&map_words(&noncanonical)[..2], &[0, u64::MAX - Q]);
    }

    #[cfg(not(feature = "mds"))]
    #[test]
    fn chunk96_reference() {
        let raw = xof(&[37; 16], H / 8);
        for (v, chunk) in map_words(&raw).iter().zip(raw.chunks_exact(12)) {
            let m = chunk
                .iter()
                .rev()
                .fold(0u128, |v, &digit| v * 256 + digit as u128);
            assert_eq!(*v as u128, m % Q as u128);
        }
    }
    #[test]
    fn full_r1_projection() {
        let x = [0xadu8; 16];
        let shake = xof(&x, H / 8);
        let (s, suffix) = make(&x, &shake);
        assert_eq!(s.len(), 147520);
        assert_eq!(suffix.len(), 52224);
        let mut bits: Vec<_> = x
            .iter()
            .chain(&shake)
            .flat_map(|&b| (0..8).map(move |i| (b >> i) & 1))
            .collect();
        bits.extend(suffix);
        assert!(bits.iter().all(|&v| v < 2));
        let gamma = [0x7123456789abcdef, 0xabcdef0123456789];
        for alpha in [[42, 91], [pow(7, (Q - 1) / (2 * N as u64)), 0], [0, 0]] {
            let (c, t) = project(&s, alpha, gamma).unwrap();
            assert_eq!(c.len(), X + H + SUFFIX);
            let actual = c
                .iter()
                .zip(&bits)
                .fold([0, 0], |z, (&v, &b)| plus(z, scale(v, b as u64)));
            assert!(actual == t);
            assert!(plus(actual, c[X]) != t); // first SHAKE bit changes by ±1
            assert!(plus(actual, c[0]) != t);
        }
        let mut invalid = s.clone();
        let start = invalid.len() - 8;
        invalid[start..].copy_from_slice(&Q.to_le_bytes());
        assert!(project(&invalid, [1, 1], gamma).is_err());
        assert!(project(&s[1..], [1, 1], gamma).is_err());
        assert!(project(&s, [1, 1], [Q, 0]).is_err());
        assert!(project(&s, [Q, 0], gamma).is_err());
    }
}

#[path = "server.rs"]
pub mod server;
