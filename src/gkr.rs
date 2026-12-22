//! Masked sumchecks over GF(2^128). Every public constraint is
//! reconstructed from the public statement and the same Longfellow session.
//! The verifier path takes no trace. Constants in characteristic two add by XOR.
use super::*;
use keccak::BLOCK_ROUNDS;
#[path = "dense.rs"]
mod dense;
#[path = "first.rs"]
mod first;
#[path = "joint.rs"]
mod joint;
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
    // A paired layer has a single coefficient stream, followed by two
    // independent terminals. Never share their input, cross or product pads.
    let terminal = |s: &mut [u128], off: usize| {
        s[off + 3] = mul(s[off], s[off + 1]);
        off + 4
    };
    for j in 1..=role.keccak_layers() {
        off += 2 * CHI_ROUNDS;
        if j <= role.paired_layers() {
            off += j - Role::shared_prefix(j);
        }
        off = terminal(&mut s, off + 1); // additional linear F pad
        if j <= role.paired_layers() {
            off = terminal(&mut s, off);
        }
    }
    for j in role.paired_layers() + 1..=role.depth() {
        off = terminal(&mut s, off + 2 * j);
    }
    assert_eq!(off, role.pads());
    s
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

/// The independent terminal messages are all fixed before drawing either
/// child batching challenge. Entries are (masked value, committed pad index).
struct Terminal {
    linear: Option<(u128, usize)>,
    b: (u128, usize),
    c: (u128, usize),
    rho: u128,
}

impl Terminal {
    fn batch(self, a: u128) -> Lin {
        let (b, ib) = self.b;
        let (c, ic) = self.c;
        let mut out = Lin::new(0);
        if let Some((f, i)) = self.linear {
            let a2 = mul(a, a);
            out.k = f ^ mul(a, b) ^ mul(a2, c);
            out.term(i, self.rho);
            out.term(ib, mul(self.rho, a));
            out.term(ic, mul(self.rho, a2));
        } else {
            out.k = b ^ mul(a, c);
            out.term(ib, self.rho);
            out.term(ic, mul(self.rho, a));
        }
        out
    }
}

/// A verifier retains only the affine claim, previous point and selector.
struct TreeState {
    claim: Lin,
    previous: Vec<u128>,
    beta: u128,
    levels: Option<Vec<(Vec<u128>, Vec<u128>)>>,
}

impl TreeState {
    fn take_level(&mut self) -> Res<Option<(Vec<u128>, Vec<u128>)>> {
        self.levels
            .as_mut()
            .map(|levels| levels.pop().ok_or_else(|| "missing tree layer".to_string()))
            .transpose()
    }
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

    /// Commit each outgoing coefficient to the transcript under its own
    /// precommitted pad. Retain the unmasked evaluation as an affine claim.
    fn reduce_round(
        &mut self,
        claim: &mut Lin,
        round: dense::Round,
        message: joint::Message,
    ) -> Res<(u128, u128)> {
        let (mut words, count) = match message {
            joint::Message::Quadratic([a, b]) => ([a, b, 0], 2),
            joint::Message::Cubic(cs) => (cs, 3),
        };
        let start = self.pad;
        for word in &mut words[..count] {
            let (_, pad) = self.next();
            *word = self.msg(*word ^ pad)?;
        }
        let r = self.draw();
        let [a, b, c, factor] = round.coefficients(r);
        let [scale, m0, m1, m2] = if count == 3 {
            joint::cubic_weights(r)
        } else {
            [a, b, c, 0]
        };
        claim.scale(scale);
        for (j, k) in [m0, m1, m2].into_iter().take(count).enumerate() {
            claim.k ^= mul(k, words[j]);
            claim.term(start + j, k);
        }
        Ok((r, factor))
    }

    // Always retain the full terminal identity, even in joint mode. Each
    // call uses fresh pads and a separate nonzero challenge for the cross term.
    fn terminal(
        &mut self,
        claim: &mut Lin,
        chi: bool,
        weight: u128,
        [va, vb, vc]: [u128; 3],
    ) -> Res<Terminal> {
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
        Ok(Terminal {
            linear: chi.then_some((ma, ia)),
            b: (mb, ib),
            c: (mc, ic),
            rho,
        })
    }

    /// An ordinary layer has either Keccak factors or a previous tree
    /// point. A paired layer also carries the independent tree claim.
    fn layer(
        &mut self,
        mut claim: Lin,
        mut data: Option<Columns>,
        factors: Option<(&[u128], &[u128], usize)>,
        prev_tree: Option<(&[u128], u128)>,
        mut paired: Option<&mut TreeState>,
    ) -> Res<(Lin, Vec<u128>, u128)> {
        let chi = factors.is_some();
        let n = if chi {
            CHI_ROUNDS
        } else {
            prev_tree.ok_or("missing tree factors")?.0.len() + 1
        };
        // Keccak folds the block variables before the eleven wires.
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
            if block.len() != BLOCK_ROUNDS || wire.len() != 2048 {
                return Err("Keccak factors".into());
            }
        }
        let mut partner = if let Some(state) = paired.as_deref_mut() {
            let (block, _, _) = factors.ok_or("missing joint Keccak factors")?;
            let depth = state.previous.len() + 1;
            let shared = Role::shared_prefix(depth);
            if prev_tree.is_some()
                || depth > CHI_ROUNDS
                || block[..shared] != state.previous[..shared]
            {
                return Err("joint layer shape or equality mismatch".into());
            }
            // Both incoming claims, the two selectors and the carry message
            // have already been fixed. Batch afresh at every paired layer.
            let mix = self.rho();
            let mut rhs = std::mem::take(&mut state.claim);
            rhs.scale(mix);
            claim.add(rhs);
            let level = state.take_level()?;
            Some(joint::Partner::new(
                std::mem::take(&mut state.previous),
                state.beta,
                shared,
                mix,
                level,
            ))
        } else {
            None
        };
        for step in 0..n {
            let round = if let Some((previous, beta)) = prev_tree {
                if step == 0 {
                    Round::Selector(beta)
                } else {
                    Round::Equality(previous[step - 1])
                }
            } else if step < BLOCK_ROUNDS {
                Round::Equality(factors.unwrap().0[step])
            } else {
                Round::Wire
            };
            let cs = if let Some((block, w, a)) = packed.filter(|_| step < BLOCK_ROUNDS) {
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
                    let mut cs = simd::wire_quadratic(&z.a, &z.b, &z.c);
                    if partner.as_ref().is_some_and(|other| step < other.depth()) {
                        cs[1] = joint::wire_linear(&z.a, &z.b, &z.c, cs);
                    }
                    cs
                }
            } else {
                [0; 3]
            };
            let message = if let Some(other) = &partner {
                other.message(step, factors.unwrap().0, leading, cs)
            } else {
                joint::Message::Quadratic(round.message(leading, cs))
            };
            let (r, factor) = self.reduce_round(&mut claim, round, message)?;
            leading = mul(leading, factor);
            points.push(r);
            if let Some(other) = &mut partner {
                other.fold(step, factors.unwrap().0, r);
            }
            if let Some((_, w, a)) = packed {
                if step < BLOCK_ROUNDS {
                    match step {
                        0 => {}
                        1 => rows = keccak::expand(a, points[0], r),
                        _ => dense::fold(&mut rows, r),
                    }
                    if step + 1 == BLOCK_ROUNDS {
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
        let values = data.as_ref().map_or([0; 3], |z| [z.a[0], z.b[0], z.c[0]]);
        let primary = self.terminal(&mut claim, chi, weight, values)?;
        let secondary = if let Some(other) = partner {
            let depth = other.depth();
            let (weight, values) = other.terminal();
            Some((depth, self.terminal(&mut claim, false, weight, values)?))
        } else {
            None
        };
        if let Some(p) = self.w {
            if claim.at(&p.pads) != 0 {
                return Err("prover layer consistency check failed".into());
            }
        }
        self.rows.push(claim);
        // Independent child claims, only after both masked terminals.
        let a = self.draw();
        if let Some((depth, terminal)) = secondary {
            let state = paired.ok_or("missing joint tree")?;
            state.beta = self.draw();
            state.claim = terminal.batch(state.beta);
            state.previous = points[..depth].to_vec();
        }
        Ok((primary.batch(a), points, a))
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
    fn shake(&mut self, mut tree: Option<&mut TreeState>) -> Res<[SpongeBoundary; 2]> {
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
            let partner = tree
                .as_deref_mut()
                .filter(|state| state.previous.len() < Role::Client.paired_layers());
            let (next, point, a) = self.layer(claim, None, Some((&block, &w, r)), None, partner)?;
            claim = next;
            let prefix = contract(&b, &point[..BLOCK_ROUNDS]);
            let e = eq(&point[BLOCK_ROUNDS..]);
            for (weight, &v) in w.iter_mut().zip(&e) {
                *weight = mul(*weight, mul(prefix, v));
            }
            w = keccak::transpose_weighted(&e, &w, a);
            block.copy_from_slice(&point[..BLOCK_ROUNDS]);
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

    fn start_tree(
        &mut self,
        c: &[[u64; 2]],
        y: [u64; 2],
        role: Role,
    ) -> Res<(tree::Leaves, TreeState)> {
        let l = c.len();
        let n = tree::width(l);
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
        let leaves = tree::compact(c, [m as u32, (m >> 32) as u32], simd::power_rows)?;
        let roots = tree::roots(y);
        let levels = self.w.map(|p| {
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
        Ok((
            leaves,
            TreeState {
                claim: Lin::new(roots[0] ^ mul(a, roots[1])),
                previous: Vec::new(),
                beta: a,
                levels,
            },
        ))
    }

    fn tree(&mut self, c: &[[u64; 2]], y: [u64; 2], role: Role) -> Res<Boundary> {
        let (leaves, mut state) = self.start_tree(c, y, role)?;
        for _ in 0..role.depth() {
            let data = state
                .take_level()?
                .map(|(b, c)| Columns { a: vec![0], b, c });
            (state.claim, state.previous, state.beta) = self.layer(
                state.claim,
                data,
                None,
                Some((&state.previous, state.beta)),
                None,
            )?;
        }
        Self::leaf_boundary(leaves, state, role)
    }

    fn leaf_boundary(mut leaves: tree::Leaves, state: TreeState, role: Role) -> Res<Boundary> {
        let TreeState {
            mut claim,
            mut previous,
            beta,
            levels,
        } = state;
        let l = role.active();
        let h = tree::carry(l);
        if tree::width(l) != 1 << role.depth()
            || previous.len() != role.depth()
            || levels.is_some_and(|v| !v.is_empty())
        {
            return Err("tree shape".into());
        }
        if role.paired_layers() != 0 {
            // Convert selector-last transcript order back to the ordinary
            // low-bit-first leaf address order, including the coordinate.
            previous.reverse();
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
    // In joint mode the carry precedes the sponge claim. Count preparation
    // and the final projection as tree time, all mixed rounds as Keccak time.
    let (mut early_tree, tree_prepare_ms) = if role.paired_layers() != 0 {
        let state = s.start_tree(&c, y, role)?;
        (Some(state), ms(now))
    } else {
        (None, 0.0)
    };
    let now = if early_tree.is_some() {
        Instant::now()
    } else {
        now
    };
    let sponge = if role == Role::Client {
        Some(s.shake(early_tree.as_mut().map(|(_, state)| state))?)
    } else {
        None
    };
    tm.keccak_ms = ms(now);
    let now = Instant::now();
    let mut out = if let Some((leaves, state)) = early_tree {
        Session::leaf_boundary(leaves, state, role)?
    } else {
        s.tree(&c, y, role)?
    };
    if let Some(checks) = sponge {
        // Independent random batching of the three input equations, only
        // after the final layer reduction. Padding and sponge shifts are fixed.
        for (i, row) in checks.into_iter().enumerate() {
            row.add_to(&mut out, i == 1, s.draw());
        }
    }
    if s.pad != role.pads()
        || s.sent.len() != role.messages()
        || s.rows.len() != role.terminal_checks()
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
    tm.tree_ms = tree_prepare_ms + ms(now);
    Ok((CommitmentStatement { claim, a, b }, s.sent))
}
