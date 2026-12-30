//! Public expansions and canonical little-endian polynomial encodings.
//! A message contains the commitment on limb one, followed by full-precision
//! polynomials in limb order. There is no padding between 57-bit coefficients.
use super::{
    params::*,
    ring::{self, add, mul, pow},
    Res, Role,
};
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    Shake256,
};
use std::sync::OnceLock;

pub fn encode(words: &[u64]) -> Vec<u8> {
    assert_eq!(words.len() % N, 0);
    if B == 64 {
        return words.iter().flat_map(|v| v.to_le_bytes()).collect();
    }
    let mut out = Vec::with_capacity(words.len() * B / 8);
    let (mut buf, mut n) = (0u128, 0usize);
    for &w in words {
        buf |= (w as u128) << n;
        n += B;
        while n >= 8 {
            out.push(buf as u8);
            buf >>= 8;
            n -= 8;
        }
    }
    out
}
pub fn decode(data: &[u8], q: u64) -> Res<Vec<u64>> {
    if data.len() % POLY != 0 {
        return Err("partial ring element".into());
    }
    let mut out = Vec::with_capacity(data.len() / POLY * N);
    if B == 64 {
        out.extend(
            data.chunks_exact(8)
                .map(|v| u64::from_le_bytes(v.try_into().unwrap())),
        );
    } else {
        let (mut buf, mut n) = (0u128, 0usize);
        for &b in data {
            buf |= (b as u128) << n;
            n += 8;
            if n >= B {
                out.push(buf as u64 & (u64::MAX >> (64 - B)));
                buf >>= B;
                n -= B;
            }
        }
    }
    if out.iter().any(|&x| x >= q) {
        return Err("noncanonical coefficient".into());
    }
    Ok(out)
}

/// A fresh XOF stream for every role, rank and limb. All seeds have fixed
/// lengths within a domain. Rejection, rather than reduction, gives uniform words.
pub fn expand(tag: &[u8], seed: &[u8], i: usize, len: usize) -> Vec<u64> {
    let mut h = Shake256::default();
    h.update(b"Beasley/v1/");
    h.update(&[M as u8, i as u8]);
    h.update(tag);
    h.update(seed);
    let mut reader = h.finalize_xof();
    let mut out = Vec::with_capacity(len);
    while out.len() < len {
        let mut block = [0u8; 136];
        reader.read(&mut block);
        for bytes in block.chunks_exact(8) {
            let v = u64::from_le_bytes(bytes.try_into().unwrap()) >> (64 - B);
            if v < QS[i] {
                out.push(v);
                if out.len() == len {
                    break;
                }
            }
        }
    }
    out
}
pub fn residue(q: u64, x: i64) -> u64 {
    if x < 0 {
        q - x.unsigned_abs()
    } else {
        x as u64
    }
}
pub fn lift(q: u64, x: &[i64]) -> Vec<u64> {
    x.iter().map(|&a| residue(q, a)).collect()
}

pub fn signs(x: &[i64]) -> Vec<u8> {
    x.iter()
        .map(|&z| u8::from(z > 0))
        .chain(x.iter().map(|&z| u8::from(z < 0)))
        .collect()
}
pub fn noise_bits(data: &mut Vec<u8>, xs: &[i64], width: usize) {
    let bound = (1i64 << (width - 1)) - 1;
    for &x in xs {
        assert!(x.abs() <= bound);
        let v = if x < 0 { x + bound } else { x };
        for j in 0..width - 1 {
            data.push(((v >> j) & 1) as u8)
        }
        data.push((x < 0) as u8);
    }
}

pub(super) struct RequestMatrix {
    pub c1: Vec<u8>,
    pub rows: [Vec<u64>; LIMBS],
}
impl RequestMatrix {
    pub fn new(c1: &[u8]) -> Self {
        assert_eq!(c1.len(), C1);
        Self {
            c1: c1.to_vec(),
            rows: std::array::from_fn(|i| expand(b"Vr", c1, i, 2 * M * M * N)),
        }
    }
    pub fn transposed(&self, i: usize) -> Vec<u64> {
        transpose(&self.rows[i], 2 * M, M)
    }
}

pub(super) struct CommitmentKey {
    pub coeff: Vec<u64>,
    prepared: ring::PreparedMatrix,
    role: Role,
}
impl Role {
    pub(super) fn dimensions(self) -> (usize, usize, usize) {
        match self {
            Self::Client => (M1, K1, (4 * M + 1).div_ceil(M1)),
            Self::Server => (M2, K2, (2 * M).div_ceil(M2)),
        }
    }
    /// Fold the public message base into lower rows once, in both algorithms.
    fn matrix(self, seed: &[u8]) -> Vec<u64> {
        assert_eq!(seed.len(), 32);
        let (rows, k, c) = self.dimensions();
        let mut mat = expand(
            if self == Self::Client { b"ck1" } else { b"ck2" },
            seed,
            0,
            (NC + rows) * k * N,
        );
        for a in &mut mat[NC * k * N..] {
            *a = mul(QS[0], *a, 1 << c);
        }
        mat
    }
}
impl CommitmentKey {
    pub fn new(role: Role, seed: &[u8]) -> Self {
        let coeff = role.matrix(seed);
        let prepared = ring::PreparedMatrix::new(QS[0], &coeff, role.dimensions().1);
        Self {
            role,
            coeff,
            prepared,
        }
    }
    pub fn commit(&self, message: &[u8], rho: &[i64]) -> Vec<u8> {
        let (rows, k, c) = self.role.dimensions();
        assert_eq!(rho.len(), k * N);
        assert!(message.len() <= rows * c * N);
        let mut v = self.prepared.apply(&lift(QS[0], rho));
        for (i, &bit) in message.iter().enumerate() {
            let j = (NC + i / N / c) * N + i % N;
            v[j] = add(QS[0], v[j], (bit as u64) << (i / N % c));
        }
        encode(&v)
    }
}

pub fn transpose(mat: &[u64], rows: usize, cols: usize) -> Vec<u64> {
    assert_eq!(mat.len(), rows * cols * N);
    let mut out = vec![0; mat.len()];
    for i in 0..rows {
        for j in 0..cols {
            let a = (i * cols + j) * N;
            let b = (j * rows + i) * N;
            out[b..b + N].copy_from_slice(&mat[a..a + N]);
        }
    }
    out
}

/// C[i,j] = 1 / (i - (MN+j)); adjacent diagonals share the same inverse.
pub fn cauchy(i: usize) -> &'static [u64] {
    static CACHE: [OnceLock<Vec<u64>>; LIMBS] = [const { OnceLock::new() }; LIMBS];
    CACHE[i].get_or_init(|| {
        let q = QS[i];
        let inverses: Vec<_> = (0..M * N + EXTRA_WORDS)
            .map(|v| pow(q, q - 1 - v as u64, q - 2))
            .collect();
        (0..M * N)
            .flat_map(|r| {
                let t = M * N - 1 - r;
                inverses[t..t + EXTRA_WORDS].iter().copied()
            })
            .collect()
    })
}
pub fn message(shake: &[u8], i: usize) -> Vec<u64> {
    let q = QS[i];
    let offset = i * LIMB_BITS / 8;
    let bytes = &shake[offset..offset + LIMB_BITS / 8];
    let mut z = Vec::with_capacity(M * N + EXTRA_WORDS);
    let (mut bits, mut have) = (0u128, 0usize);
    for &byte in bytes {
        bits |= (byte as u128) << have;
        have += 8;
        if have >= B {
            let raw = bits as u64 & (u64::MAX >> (64 - B));
            z.push(if raw >= q { raw - q } else { raw });
            bits >>= B;
            have -= B;
        }
    }
    let (out, tail) = z.split_at_mut(M * N);
    for (w, row) in out.iter_mut().zip(cauchy(i).chunks_exact(EXTRA_WORDS)) {
        for (&a, &b) in row.iter().zip(tail.iter()) {
            *w = add(q, *w, mul(q, a, b));
        }
    }
    z.truncate(M * N);
    z
}
