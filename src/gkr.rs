//! Masked quadratic sumchecks over GF(2^128). Every public constraint is
//! reconstructed from the public statement and the same Longfellow session.
//! The verifier path takes no trace. Constants in characteristic two add by XOR.
use super::*;
#[path = "dense.rs"]
mod dense;
#[path = "first.rs"]
mod first;
#[path = "simd.rs"]
mod simd;
use simd::{fold, outer};

// The final pad of each terminal block is the product of its two nonlinear
// masks. It is committed at the same time as the other pads, before rho.
// Its value affects the quadratic term only, never the constant term.
pub(super) fn sample_pads(role: Role) -> Vec<u128> {
    let mut s: Vec<_> = random(role.pads() * 16)
        .chunks_exact(16)
        .map(|w| u128::from_le_bytes(w.try_into().unwrap()))
        .collect();
    let mut off = usize::from(role == Role::Client);
    for (n, chi) in schedule(role) {
        off += 2 * n + usize::from(chi);
        s[off + 3] = mul(s[off], s[off + 1]);
        off += 4;
    }
    assert_eq!(off, role.pads());
    s
}

// (variables, is_keccak) in transcript order, shared by the pad sampler
// and the proof layout. The server has no sponge claim or Keccak layers.
fn schedule(role: Role) -> impl Iterator<Item = (usize, bool)> {
    (0..role.keccak_layers())
        .map(|_| (CHI_ROUNDS, true))
        .chain((1..=role.depth()).map(|n| (n, false)))
}

#[derive(Default, Clone)]
struct Lin {
    // k + sum_i v[i].1 * pad[v[i].0], with XOR as field addition.
    k: u128,
    v: Vec<(usize, u128)>,
}

impl Lin {
    fn new(k: u128) -> Self {
        Self { k, v: Vec::new() }
    }

    fn term(&mut self, i: usize, c: u128) {
        self.v.push((i, c));
    }

    fn scale(&mut self, a: u128) {
        self.k = mul(self.k, a);
        for x in &mut self.v {
            x.1 = mul(x.1, a);
        }
    }

    fn add(&mut self, other: Self) {
        self.k ^= other.k;
        self.v.extend(other.v)
    }

    fn at(&self, p: &[u128]) -> u128 {
        self.v.iter().fold(self.k, |s, &(i, a)| s ^ mul(a, p[i]))
    }

    fn to_affine(self) -> Affine<E> {
        Affine {
            constant: E::from(self.k),
            terms: self.v.into_iter().map(|(i, c)| (i, E::from(c))).collect(),
        }
    }
}

fn eq(r: &[u128]) -> Vec<u128> {
    simd::tensor(r, None)
}

fn contract(v: &[u128], p: &[u128]) -> u128 {
    let mut a = v.to_vec();
    for &r in p {
        fold(&mut a, r);
    }
    a[0]
}

struct Session<'t, 's> {
    t: TranscriptRef<'t>,
    f: &'s F,
    w: Option<&'s Secret>,
    incoming: &'s [u128],
    sent: Vec<u128>,
    pad: usize,
    rows: Vec<Lin>,
}

impl Session<'_, '_> {
    fn draw(&mut self) -> u128 {
        self.t.draw(|r| r.elt_field(self.f)).to_u128()
    }

    fn rho(&mut self) -> u128 {
        self.t.draw(|r| r.nonzero(self.f)).to_u128()
    }

    fn challenge(&mut self) -> Res<[u64; 2]> {
        let mut c = [0; 2];
        for v in &mut c {
            let mut ok = false;
            for _ in 0..16 {
                let a = self.draw() as u64;
                if a < tree::Q {
                    *v = a;
                    ok = true;
                    break;
                }
            }
            if !ok {
                return Err("Goldilocks rejection sampling exhausted".into());
            }
        }
        Ok(c)
    }
    // Always absorb the exact word sent or received before the next draw.
    fn msg(&mut self, m: u128) -> Res<u128> {
        let z = if self.w.is_some() {
            m
        } else {
            *self
                .incoming
                .get(self.sent.len())
                .ok_or("missing GKR response")?
        };
        self.t.send(&Element(self.f, E::from(z)));
        self.sent.push(z);
        Ok(z)
    }

    fn next(&mut self) -> (usize, u128) {
        let i = self.pad;
        self.pad += 1;
        (i, self.w.map_or(0, |p| p.pads[i]))
    }
    // Factor the publicly known current weight out of each block and
    // tree sumcheck. Once the block coordinates have been folded, absorb
    // the remaining nonseparable weights into two linear maps on the wires.
    // All three cases require just two independently masked coefficients.
    fn layer(
        &mut self,
        mut claim: Lin,
        mut data: Option<Columns>,
        factors: Option<(&[u128], &[u128], usize)>,
        prev_tree: Option<(&[u128], u128)>,
    ) -> Res<(Lin, Vec<u128>, u128)> {
        let chi = factors.is_some();
        let n = if chi {
            CHI_ROUNDS
        } else {
            prev_tree.ok_or("missing tree factors")?.0.len() + 1
        };
        // Keccak folds the eight block variables before the eleven wires.
        // The verifier never needs the packed trace or a dense block table.
        let packed = factors.and_then(|(block, wire, round)| {
            self.w.map(|p| (block, wire, p.trace[round].as_slice()))
        });
        let mut rows = Vec::new();
        // Prover-local, discarded on exit from this layer.
        let mut values = Vec::new();
        let mut points = Vec::with_capacity(n);
        let mut leading = 1u128;
        use dense::Round;
        if let Some((block, wire, _)) = factors {
            if block.len() != 8 || wire.len() != 2048 {
                return Err("Keccak factors".into());
            }
        }
        for step in 0..n {
            let round = if let Some((previous, beta)) = prev_tree {
                if step == 0 {
                    Round::Selector(beta)
                } else {
                    Round::Equality(previous[step - 1])
                }
            } else if step < 8 {
                Round::Equality(factors.unwrap().0[step])
            } else {
                Round::Wire
            };
            let cs = if let Some((block, w, a)) = packed.filter(|_| step < 8) {
                // Duplicate each trailing weight on both endpoints, making
                // the existing packed contraction return a quadratic.
                let ws = simd::tensor(&block[step + 1..], Some(1));
                match step {
                    0 => first::first(a, &ws, w, &mut values),
                    1 => first::second(a, &ws, w, points[0], &mut values),
                    _ => dense::cached(&rows, &ws, w, points[step - 1], &mut values),
                }
            } else if let Some(z) = &data {
                if let Some((previous, _)) = prev_tree {
                    // Unit leading factor, including on omitted leaf pairs.
                    simd::trimmed_cubic(&z.b, &z.c, &previous[step..], 1, 0)
                } else {
                    simd::wire_quadratic(&z.a, &z.b, &z.c)
                }
            } else {
                [0; 3]
            };
            let [v0, v1] = round.message(leading, cs);
            let (i, s0) = self.next();
            let (_, s1) = self.next();
            let m0 = self.msg(v0 ^ s0)?;
            let m1 = self.msg(v1 ^ s1)?;
            let r = self.draw();
            let [a, b, c, factor] = round.coefficients(r);
            leading = mul(leading, factor);
            points.push(r);
            claim.scale(a);
            claim.k ^= mul(b, m0) ^ mul(c, m1);
            claim.term(i, b);
            claim.term(i + 1, c);
            if let Some((_, w, a)) = packed {
                if step < 8 {
                    match step {
                        0 => {}
                        1 => rows = keccak::expand(a, points[0], r),
                        _ => dense::fold(&mut rows, r),
                    }
                    if step == 7 {
                        if rows.len() != STATE_BITS {
                            return Err("block reduction shape".into());
                        }
                        data = Some(Columns::weighted(&rows, &outer(&[leading], w)));
                    }
                    continue;
                }
            }
            if let Some(z) = data.as_mut() {
                z.fold(r, chi);
                if !chi {
                    tree::restore_columns(&mut z.b, &mut z.c, 1 << (n - step - 1));
                }
            }
        }
        let weight = if let Some((previous, beta)) = prev_tree {
            let terminal = tree::terminal_weight(previous, beta, &points);
            if self.w.is_some() && leading != terminal {
                return Err("tree weight contraction failed".into());
            }
            terminal
        } else {
            // Keccak terminals already include every weight in F and D.
            1
        };
        let [va, vb, vc] = data.as_ref().map_or([0; 3], |z| [z.a[0], z.b[0], z.c[0]]);
        // Fresh pad D masks the cross coefficient before sampling nonzero rho.
        let (ia, pa) = if chi { self.next() } else { (0, 0) };
        let (ib, pb) = self.next();
        let (ic, pc) = self.next();
        let (id, pd) = self.next();
        let (ip, _) = self.next();
        let d = self.msg(mul(vb, pc) ^ mul(vc, pb) ^ pd)?;
        let rho = self.rho();
        let ma = if chi { self.msg(va ^ mul(rho, pa))? } else { 0 };
        let mb = self.msg(vb ^ mul(rho, pb))?;
        let mc = self.msg(vc ^ mul(rho, pc))?;
        let mut val = mul(mb, mc) ^ mul(rho, d);
        let wr = mul(weight, rho);
        if chi {
            val ^= ma;
            claim.term(ia, wr);
        }
        claim.k ^= mul(weight, val);
        claim.term(id, wr);
        claim.term(ip, mul(wr, rho));
        if let Some(p) = self.w {
            if claim.at(&p.pads) != 0 {
                return Err("prover layer consistency check failed".into());
            }
        }
        self.rows.push(claim);
        // Fresh powers only after all masked terminal values are fixed.
        let a = self.draw();
        let a2 = mul(a, a);
        let mut out = Lin::new(0);
        if chi {
            out.k = ma ^ mul(a, mb) ^ mul(a2, mc);
            out.term(ia, rho);
            out.term(ib, mul(rho, a));
            out.term(ic, mul(rho, a2));
        } else {
            out.k = mb ^ mul(a, mc);
            out.term(ib, rho);
            out.term(ic, mul(rho, a));
        }
        Ok((out, points, a))
    }
}

struct Columns {
    a: Vec<u128>,
    b: Vec<u128>,
    c: Vec<u128>,
}

impl Columns {
    // On the remaining Boolean wires, W(A+C+BC)=F+DG where
    // F=W(A+C), D=WB and G=C. Their multilinear extensions are folded
    // separately, so a round really has degree two, not three.
    fn weighted(row: &[u128], w: &[u128]) -> Self {
        let lanes = |shift: usize| {
            let mut data = vec![0u128; 2048];
            for y in 0..5 {
                for x in 0..5 {
                    let start = 64 * (x + 5 * y);
                    let src = 64 * ((x + shift) % 5 + 5 * y);
                    data[start..start + 64].copy_from_slice(&row[src..src + 64]);
                }
            }
            data
        };
        let (mut a, mut b, c) = (lanes(0), lanes(1), lanes(2));
        for i in 0..STATE_BITS {
            a[i] = mul(w[i], a[i] ^ c[i]);
            b[i] = mul(w[i], b[i]);
        }
        Self { a, b, c }
    }

    fn fold(&mut self, r: u128, chi: bool) {
        if chi {
            fold(&mut self.a, r);
        }
        fold(&mut self.b, r);
        fold(&mut self.c, r);
    }
}

// Bit slicing uses x || all Keccak states || commitment signs || OTP for R1.
// R2 uses only the exact-range encoded witness || OTP.
/// A linear equation linking the last reduction to the committed bits.
struct Boundary {
    weights: Vec<u128>,
    rhs: Lin,
}

fn iota(round: usize, blocks: &[u128], wire: &[u128]) -> u128 {
    let b = blocks[..keccak::BLOCKS].iter().fold(0, |x, &y| x ^ y);
    let c = (0..64)
        .filter(|&j| keccak::RC[round] >> j & 1 != 0)
        .fold(0, |x, j| x ^ wire[j]);
    mul(b, c)
}

// Keep the two sponge equations as rank-one arrays until their
// independent batching scalars are sampled after the tree reduction.
struct SpongeBoundary {
    blocks: Vec<u128>,
    wires: Vec<u128>,
    rhs: Lin,
}

impl SpongeBoundary {
    fn add_to(self, dst: &mut Boundary, bottom: bool, lambda: u128) {
        let Self {
            blocks,
            wires,
            mut rhs,
        } = self;
        let start = usize::from(bottom);
        if bottom {
            simd::add_scaled(
                &mut dst.weights[..INPUT_BITS],
                &wires[..INPUT_BITS],
                mul(lambda, blocks[0]),
            );
        }
        for (v, &b) in dst.weights[INPUT_BITS..INPUT_BITS + ALL_STATE_BITS]
            .chunks_exact_mut(STATE_BITS)
            .zip(&blocks[start..keccak::BLOCKS])
        {
            simd::add_scaled(v, &wires[..STATE_BITS], mul(b, lambda));
        }
        rhs.scale(lambda);
        dst.rhs.add(rhs);
    }
}

impl Session<'_, '_> {
    fn shake(&mut self) -> Res<[SpongeBoundary; 2]> {
        let r: Vec<_> = (0..CHI_ROUNDS).map(|_| self.draw()).collect();
        let mut block = r[11..].to_vec();
        let mut b = eq(&block);
        let mut w = eq(&r[..11]);
        let value = self.w.map_or(0, |p| {
            p.data[INPUT_BITS..INPUT_BITS + ALL_STATE_BITS]
                .chunks_exact(STATE_BITS)
                .zip(&b)
                .fold(0, |value, (row, &block)| {
                    value ^ mul(block, dotbits(&w[..STATE_BITS], row))
                })
        });
        let (i, pad) = self.next();
        let mut claim = Lin::new(self.msg(value ^ pad)?);
        claim.term(i, 1);
        let output = SpongeBoundary {
            blocks: b.clone(),
            wires: w.clone(),
            rhs: claim.clone(),
        };
        for r in (0..keccak::RC.len()).rev() {
            claim.k ^= iota(r, &b, &w);
            let (next, point, a) = self.layer(claim, None, Some((&block, &w, r)), None)?;
            claim = next;
            let prefix = contract(&b, &point[..8]);
            let e = eq(&point[8..]);
            for (weight, &v) in w.iter_mut().zip(&e) {
                *weight = mul(*weight, mul(prefix, v));
            }
            w = keccak::transpose_weighted(&e, &w, a);
            block.copy_from_slice(&point[..8]);
            b = eq(&block);
        }
        let pad = (INPUT_BITS..STATE_BITS)
            .filter(|&j| keccak::padding_bit(j) != 0)
            .fold(0, |v, j| v ^ w[j]);
        claim.k ^= mul(b[0], pad);
        Ok([
            output,
            SpongeBoundary {
                blocks: b,
                wires: w,
                rhs: claim,
            },
        ])
    }

    fn tree(&mut self, c: &[[u64; 2]], y: [u64; 2], role: Role) -> Res<Boundary> {
        let l = c.len();
        let n = tree::width(l);
        let h = tree::carry(l);
        if l != role.active() || y.iter().any(|&a| a >= tree::Q) {
            return Err("projection dimensions".into());
        }
        let masked = if let Some(p) = self.w {
            let words = tree::mask(c, y, &p.active, &p.data[role.otp()..])?;
            words[0] as u128 | ((words[1] as u128) << 32)
        } else {
            0
        };
        let m = self.msg(masked)?;
        if m >> 64 != 0 {
            return Err("noncanonical quotient reply".into());
        }
        let mut leaves = tree::compact(c, [m as u32, (m >> 32) as u32], simd::power_rows)?;
        let roots = tree::roots(y);
        let mut levels = self.w.map(|p| {
            let mut all = Vec::with_capacity(role.depth());
            all.push(tree::trimmed_columns(
                &leaves,
                &p.active,
                &p.data[role.otp()..],
            ));
            while all.len() < role.depth() {
                let (b, c) = all.last().unwrap();
                let (mut left, mut right) = simd::pair_products(b, c);
                tree::restore_columns(&mut left, &mut right, n >> all.len());
                all.push((left, right));
            }
            all
        });
        let a = self.draw();
        let mut claim = Lin::new(roots[0] ^ mul(a, roots[1]));
        let mut previous = Vec::new();
        let mut beta = a;
        for _ in 0..role.depth() {
            let data = levels.as_mut().map(|all| {
                let (b, c) = all.pop().unwrap();
                Columns { a: vec![0], b, c }
            });
            let (next, point, a) = self.layer(claim, data, None, Some((&previous, beta)))?;
            claim = next;
            previous = point;
            beta = a;
        }
        if n != 1 << role.depth() || previous.len() != role.depth() {
            return Err("tree shape".into());
        }
        // The default constant of every leaf is one. Because the equality
        // polynomial sums to one, all those constants contribute 1+beta.
        // Only masked carry leaves may differ. The final point's high bit
        // selects the coordinate. Reuse the low factors across both trees.
        claim.k ^= 1 ^ beta;
        let (&high, low) = previous.split_last().ok_or("empty tree")?;
        let base = eq(low);
        let mut coefs = vec![0; role.bits()];

        let [left, right] = &mut leaves.data;
        simd::project_leaves(left, right, &base, high, beta);
        // R1's rate segments and its suffix are aligned on 64-bit words.
        // Copy in runs to avoid a per-element address calculation.
        for (j, chunk) in left.chunks_exact(64).enumerate() {
            let start = role.address(64 * j);
            coefs[start..start + 64].copy_from_slice(chunk);
        }
        for j in 0..h {
            let idx = l + j;
            let mut w = base[idx / 2];
            if idx % 2 != 0 {
                w = mul(w, beta);
            }
            let r = mul(w, high);
            for (coord, weight) in [w ^ r, r].into_iter().enumerate() {
                let (c, k) = leaves.carry[coord * h + j];
                claim.k ^= mul(c ^ 1, weight);
                coefs[role.otp() + coord * h + j] = mul(k, weight);
            }
        }
        Ok(Boundary {
            weights: coefs,
            rhs: claim,
        })
    }
}

fn dotbits(c: &[u128], b: &[u8]) -> u128 {
    c.iter()
        .zip(b)
        .fold(0, |s, (&w, &v)| s ^ (w & 0u128.wrapping_sub(v as u128)))
}

/// Prover and verifier share this challenge schedule. A prover supplies a
/// witness and records outgoing words. A verifier consumes incoming words
/// and reconstructs affine constraints over the same pad positions.
pub(super) fn run(
    f: &F,
    t: TranscriptRef<'_>,
    public: &[u8],
    role: Role,
    secret: Option<&Secret>,
    incoming: &[u128],
    tm: &mut Timings,
) -> Res<(CommitmentStatement<E>, Vec<u128>)> {
    let mut s = Session {
        f,
        t,
        w: secret,
        incoming,
        sent: Vec::new(),
        pad: 0,
        rows: Vec::new(),
    };
    let now = Instant::now();
    let alpha = s.challenge()?;
    let gamma = s.challenge()?;
    let (c, y) = role.project(public, alpha, gamma)?;
    tm.project_ms = ms(now);
    let now = Instant::now();
    let sponge = if role == Role::Client {
        Some(s.shake()?)
    } else {
        None
    };
    tm.keccak_ms = ms(now);
    let now = Instant::now();
    let mut out = s.tree(&c, y, role)?;
    if let Some(checks) = sponge {
        // Independent random batching of the three input equations, only
        // after the final layer reduction. Padding and sponge shifts are fixed.
        for (i, row) in checks.into_iter().enumerate() {
            row.add_to(&mut out, i == 1, s.draw());
        }
    }
    if s.pad != role.pads()
        || s.sent.len() != role.messages()
        || s.rows.len() != role.depth() + role.keccak_layers()
    {
        return Err("transcript layout".into());
    }
    if let Some(sec) = secret {
        if dotbits(&out.weights, &sec.data) != out.rhs.at(&sec.pads) {
            return Err("prover boundary consistency check failed".into());
        }
    }
    let claim = SourceClaim {
        weights: out.weights.into_iter().map(E::from).collect(),
        rhs: out.rhs.to_affine(),
        auxiliary_count: role.pads(),
    };
    let mut a = Vec::new();
    let mut b = Vec::new();
    for row in s.rows {
        let idx = b.len();
        b.push(E::from(row.k));
        for (i, k) in row.v {
            a.push(PolygeroLinearTerm {
                c: idx,
                w: role.bits().div_ceil(128) + i,
                k: E::from(k),
            })
        }
    }
    tm.tree_ms = ms(now);
    Ok((CommitmentStatement { claim, a, b }, s.sent))
}
