//! Turn equations (7) and (8) into one set of columns per prime. The verifier
//! computes these columns solely from the public statement and the challenges.
use super::{
    encoding::*,
    params::*,
    ring::{add, mul, sub},
    Res, Role,
};

pub(super) struct Column {
    pub q: u64,
    pub coeff: Vec<u64>,
    pub target: u64,
    pub indices: std::sync::Arc<Vec<usize>>,
}

type Ext = [u64; DEG];
const ZERO: Ext = [0; DEG];
const ONE: Ext = {
    let mut v = ZERO;
    v[0] = 1;
    v
};
#[derive(Clone, Copy)]
struct Field {
    q: u64,
    base: u64,
}
impl Field {
    #[inline]
    fn plus(self, x: Ext, y: Ext) -> Ext {
        std::array::from_fn(|i| add(self.q, x[i], y[i]))
    }
    #[inline]
    fn neg(self, x: Ext) -> Ext {
        x.map(|a| sub(self.q, 0, a))
    }
    #[inline]
    fn times(self, x: Ext, k: u64) -> Ext {
        x.map(|a| mul(self.q, a, k))
    }
    #[inline]
    fn product(self, x: Ext, y: Ext) -> Ext {
        // xi^DEG = base: 7 for B2, and 5 or 2 on the two RNS limbs.
        if RNS {
            // With three coefficients and base at most five, each
            // accumulator is bounded by 11*(q-1)^2 < 2^118. Reduce
            // only once per output coordinate.
            let mut wide = [0u128; DEG];
            for (i, &a) in x.iter().enumerate() {
                for (j, &b) in y.iter().enumerate() {
                    let term = (a as u128) * (b as u128);
                    wide[(i + j) % DEG] += if i + j >= DEG {
                        term * self.base as u128
                    } else {
                        term
                    };
                }
            }
            return wide.map(|v| super::ring::reduce57(self.q, v));
        }
        let mut r = ZERO;
        for i in 0..DEG {
            for j in 0..DEG {
                let mut term = mul(self.q, x[i], y[j]);
                if i + j >= DEG {
                    term = mul(self.q, term, self.base);
                }
                let k = (i + j) % DEG;
                r[k] = add(self.q, r[k], term);
            }
        }
        r
    }
    fn powers(self, x: Ext, n: usize) -> Vec<Ext> {
        let mut v = Vec::with_capacity(n);
        let mut a = ONE;
        for _ in 0..n {
            v.push(a);
            a = self.product(a, x);
        }
        v
    }
}

struct Projection {
    f: Field,
    a: Vec<Ext>,
    g: Vec<Ext>,
    target: Ext,
    weights: Vec<Ext>,
}
impl Projection {
    fn new(i: usize, alpha: Ext, gamma: Ext, n: usize, equations: usize) -> Self {
        let f = Field {
            q: QS[i],
            base: if !RNS {
                7
            } else if i == 0 {
                5
            } else {
                2
            },
        };
        Self {
            f,
            a: f.powers(alpha, N + 1),
            g: f.powers(gamma, equations),
            target: ZERO,
            weights: vec![ZERO; n],
        }
    }
    /// Batch an entire vector of public right hand sides, starting at row r.
    fn rhs(&mut self, r: usize, v: &[u64]) {
        let f = self.f;
        for (j, poly) in v.chunks_exact(N).enumerate() {
            let val = poly
                .iter()
                .zip(&self.a)
                .fold(ZERO, |s, (&x, &a)| f.plus(s, f.times(a, x)));
            self.target = f.plus(self.target, f.product(self.g[r + j], val));
        }
    }
    /// Merge the public matrix rows with powers of gamma before the
    /// O(N) recurrence. Add a weight for each of the two signed bit planes.
    fn linear(&mut self, r: usize, mat: &[u64], cols: usize, start: usize) {
        let f = self.f;
        let mut acc = vec![ZERO; cols * N];
        for (i, row) in mat.chunks_exact(cols * N).enumerate() {
            for (a, &v) in acc.iter_mut().zip(row) {
                *a = f.plus(*a, f.times(self.g[r + i], v));
            }
        }
        let wrap = f.plus(self.a[N], ONE);
        for (j, poly) in acc.chunks_exact(N).enumerate() {
            let mut phi = poly
                .iter()
                .zip(&self.a)
                .fold(ZERO, |s, (&v, &a)| f.plus(s, f.product(v, a)));
            for k in 0..N {
                let off = start + j * N + k;
                self.weights[off] = f.plus(self.weights[off], phi);
                self.weights[off + cols * N] = f.plus(self.weights[off + cols * N], f.neg(phi));
                phi = f.plus(
                    f.product(self.a[1], phi),
                    f.neg(f.product(wrap, poly[N - 1 - k])),
                );
            }
        }
    }
    fn commitment(
        &mut self,
        role: Role,
        matrix: &[u64],
        bytes: &[u8],
        r: usize,
        start: usize,
    ) -> Res<()> {
        let f = self.f;
        let (_, k, c) = role.dimensions();
        let planes = if role == Role::Client { 4 * M } else { 2 * M };
        self.rhs(r, &decode(bytes, f.q)?);
        self.linear(r, matrix, k, start + planes * N);
        // Pack_K: x is a zero-extended, final binary polynomial.
        for j in 0..planes + usize::from(role == Role::Client) {
            let factor = f.times(self.g[r + NC + j / c], 1 << (j % c));
            let (pos, count) = if j == planes {
                (0, 128)
            } else {
                (start + j * N, N)
            };
            for z in 0..count {
                self.weights[pos + z] = f.plus(self.weights[pos + z], f.product(factor, self.a[z]));
            }
        }
        Ok(())
    }
    fn hash(&mut self, limb: usize) {
        let f = self.f;
        let mut coeff = vec![ZERO; M * N + EXTRA_WORDS];
        for (j, row) in cauchy(limb).chunks_exact(EXTRA_WORDS).enumerate() {
            let w = f.product(self.g[j / N], self.a[j % N]);
            coeff[j] = w;
            for (tail, &v) in coeff[M * N..].iter_mut().zip(row) {
                *tail = f.plus(*tail, f.times(w, v));
            }
        }
        // Place each rate bit back at its committed Keccak state address.
        for (j, mut w) in coeff.into_iter().enumerate() {
            for b in 0..B {
                let bit = limb * LIMB_BITS + j * B + b;
                self.weights[128 + (bit / 1088) * 1600 + bit % 1088] = w;
                w = f.plus(w, w);
            }
        }
    }
    fn noise(&mut self) {
        let f = self.f;
        let mut off = (2 * M + 2 * K2) * N;
        for j in 0..=2 * M {
            let width = if j == 2 * M { WIDE } else { 8 };
            for z in 0..N {
                let first = f.product(self.g[j], self.a[z]);
                let mut w = first;
                for _ in 1..width {
                    self.weights[off] = w;
                    off += 1;
                    w = f.plus(w, w);
                }
                // Signed digit of weight -(2^(width-1)-1).
                self.weights[off] = f.plus(first, f.neg(w));
                off += 1;
            }
        }
        assert_eq!(off, SERVER_BITS);
    }
    fn finish(self, out: &mut Vec<Column>) {
        let positions = std::sync::Arc::new(
            self.weights
                .iter()
                .enumerate()
                .filter_map(|(j, w)| (*w != ZERO).then_some(j))
                .collect::<Vec<_>>(),
        );
        for k in 0..DEG {
            out.push(Column {
                q: self.f.q,
                coeff: positions.iter().map(|&j| self.weights[j][k]).collect(),
                target: self.target[k],
                indices: positions.clone(),
            });
        }
    }
}

impl Role {
    pub(super) fn project(
        self,
        public: &[u8],
        alpha: [u64; T],
        gamma: [u64; T],
        matrices: super::protocol::Matrices<'_>,
    ) -> Res<Vec<Column>> {
        self.validate(public)?;
        let (pp, rest) = public.split_at(32);
        let (pk, rest) = rest.split_at(usize::from(self == Role::Server) * C2);
        let (req, response) = rest.split_at(REQ);
        let (c1, cx) = req.split_at(C1);
        if pp != matrices.pp.seed(self) || c1 != matrices.vr.c1 {
            return Err("inconsistent public matrix seed".into());
        }
        let mut out = Vec::with_capacity(T);
        let client = self == Role::Client;
        let rows = if client { M } else { 2 * M + 1 };
        let commitment_rows = NC + self.dimensions().0;
        for (i, &q) in QS.iter().enumerate() {
            let r = i * DEG..(i + 1) * DEG;
            let mut p = Projection::new(
                i,
                alpha[r.clone()].try_into().unwrap(),
                gamma[r].try_into().unwrap(),
                self.otp(),
                rows + if i == 0 { commitment_rows } else { 0 },
            );
            let c = decode(&cx[i * M * POLY..(i + 1) * M * POLY], q)?;
            let start = if client { 128 + BLOCKS * 1600 } else { 0 };
            if client {
                p.rhs(0, &c);
                p.linear(0, &matrices.vr.transposed(i), 2 * M, start);
                p.hash(i);
            } else {
                p.rhs(
                    0,
                    &decode(&response[i * rows * POLY..(i + 1) * rows * POLY], q)?,
                );
                p.linear(0, &matrices.vr.rows[i], M, 0);
                p.linear(2 * M, &c, M, 0);
                p.noise();
            }
            if i == 0 {
                p.commitment(
                    self,
                    &matrices.pp.key(self).coeff,
                    if client { c1 } else { &pk[..C2] },
                    rows,
                    start,
                )?;
            }
            p.finish(&mut out);
        }
        Ok(out)
    }
}
