//! Arithmetic for one product-tree layer paired with one Keccak layer.
//!
//! Fold the tree from the high bit down. Its last active bit then has
//! weights [1, beta]. Earlier bits use the previous layer's equality
//! factors in transcript order. After the first layer, up to mu of these also
//! occur in the block sumcheck. The aligned profile factors them out.
//!
//! On unused dimensions the tree contributes a constant times a public
//! affine factor whose Boolean sum is one. Simply repeating the constant
//! on both endpoints would erase the entire claim in characteristic two.

use super::{dense::Round, simd, BLOCK_AXES, T, TREE_COUNT};
use crate::mul;

type Triple = [u128; 3];
type Siblings = (Vec<u128>, Vec<u128>);

pub(super) enum Message {
    Quadratic([u128; 2]),
    Cubic(Triple),
}

/// The wire-only kernel computes g_0 and g_2. During overlap we also
/// need g_1 of F + D G. Recover it from both endpoints and g_2.
pub(super) fn wire_linear(f: &[u128], d: &[u128], g: &[u128], cs: Triple) -> u128 {
    let mut linear = cs[0] ^ cs[2];
    for i in (1..f.len()).step_by(2) {
        linear ^= f[i] ^ mul(d[i], g[i]);
    }
    linear
}

/// For g = g_0 + g_1 X + g_2 X² + g_3 X³ the incoming claim is
/// g_1 + g_2 + g_3. Return the coefficients on claim, g_0, g_1, g_2.
pub(super) fn cubic_weights(r: u128) -> [u128; 4] {
    let r2 = mul(r, r);
    let r3 = mul(r, r2);
    [r3, 1, r ^ r3, r2 ^ r3]
}

#[derive(Clone, Copy)]
struct Affine {
    lo: u128,
    delta: u128,
}

impl Affine {
    fn equality(t: u128) -> Self {
        Self {
            lo: 1 ^ t,
            delta: 1,
        }
    }

    fn at(self, r: u128) -> u128 {
        self.lo ^ mul(self.delta, r)
    }

    // First three coefficients of (lo + delta X) H(X).
    fn times(self, [p, q, s]: Triple) -> Triple {
        [
            mul(self.lo, p),
            mul(self.lo, q) ^ mul(self.delta, p),
            mul(self.lo, s) ^ mul(self.delta, q),
        ]
    }
}

fn scale(poly: Triple, factor: u128) -> Triple {
    poly.map(|x| mul(factor, x))
}

fn add(left: Triple, right: Triple) -> Triple {
    std::array::from_fn(|i| left[i] ^ right[i])
}

/// Restore omitted unit tails and reverse the fold order. Axis reversal
/// keeps the fresh child selector last, after all shared block factors.
#[cfg(test)]
fn high_first(input: &[u128], depth: usize) -> Vec<u128> {
    let n = 1usize << depth;
    let mut out = vec![1; n];
    let (count, width) = if input.len() == n {
        (1, n)
    } else {
        (T, n / TREE_COUNT)
    };
    assert!(depth > 0 && input.len() % count == 0);
    let stride = input.len() / count;
    assert!(stride <= width);
    for (t, chunk) in input.chunks_exact(stride).enumerate() {
        for (i, &value) in chunk.iter().enumerate() {
            let j = (t * width + i).reverse_bits() >> (usize::BITS as usize - depth);
            out[j] = value;
        }
    }
    out
}

/// At a shared transcript point the Keccak inputs F and D already include
/// all the block weights. The tree still needs its own complete prefix.
pub(super) struct Partner {
    previous: Vec<u128>,
    beta: u128,
    shared: usize,
    weight: u128,
    data: Option<Siblings>,
}

impl Partner {
    pub(super) fn new(
        previous: Vec<u128>,
        beta: u128,
        shared: usize,
        mix: u128,
        data: Option<Siblings>,
    ) -> Self {
        assert!(shared <= previous.len().min(BLOCK_AXES));
        Self {
            previous,
            beta,
            shared,
            weight: mix,
            data,
        }
    }

    pub(super) fn depth(&self) -> usize {
        self.previous.len() + 1
    }

    fn factor(&self, step: usize, block: &[u128]) -> Affine {
        if step < self.previous.len() {
            Affine::equality(self.previous[step])
        } else if step == self.previous.len() {
            Affine {
                lo: 1,
                delta: 1 ^ self.beta,
            }
        } else {
            // Dummy block axes share the Keccak weight. Dummy wire axes
            // use 1+X. Both choices have Boolean sum one.
            Affine::equality(block.get(step).copied().unwrap_or(0))
        }
    }

    /// The tree index is in the high address bits. Before these axes
    /// are folded, each live tree occupies one equal-length prefix. After
    /// them there is a single (potentially still trimmed) coordinate.
    /// Return (live entries per low group, number of low groups).
    fn shape(depth: usize, step: usize, len: usize) -> (usize, usize) {
        let dense = 1 << (depth - step);
        let trees = if step < TREE_COUNT.ilog2() as usize {
            TREE_COUNT >> step
        } else {
            1
        };
        if len == dense || trees == 1 {
            (len.min(dense / 2), 1)
        } else {
            let count = if step == 0 { T } else { trees };
            assert_eq!(len % count, 0);
            (len / count, trees / 2)
        }
    }

    /// Consume the most significant address bit while keeping all arrays
    /// in natural order. Reverse the short challenge vector instead of
    /// copying two complete bit-reversed columns at each layer.
    fn quadratic(&self, step: usize) -> Triple {
        let Some((b, c)) = &self.data else {
            return [0; 3];
        };
        if step >= self.depth() {
            return [mul(b[0], c[0]), 0, 0];
        }
        if step == self.previous.len() {
            return simd::tree_cubic(b, c, &[1], 1, 0);
        }
        let (live, groups) = Self::shape(self.depth(), step, b.len());
        let cut = live * groups;
        let (l_b, h_b) = b.split_at(cut);
        let (l_c, h_c) = c.split_at(cut);
        let keys = &self.previous[step + 1..];
        // Split the equality tensor into a short, reusable row of
        // weights and one multiplier per row. The selector occupies one
        // bit of the row index. All group bits stay above the row.
        const ROW_BITS: usize = 10;
        let local = keys.len() - groups.ilog2() as usize;
        let (high, low) = keys.split_at(keys.len() - local.min(ROW_BITS - 1));
        let remaining = |xs: &[u128], beta| {
            let points = xs.iter().rev().copied().collect::<Vec<_>>();
            simd::tensor(&points, beta)
        };
        let weights = remaining(low, Some(self.beta));
        let factors = remaining(high, None);
        let stride = factors.len() / groups;
        let width = weights.len();
        let rows = live.div_ceil(width);
        // Start with the all-one tree, whose total weight is 1+beta.
        // Replace each live row by its actual contribution. A partial
        // last row uses only the weight of its live prefix.
        let full = 1 ^ self.beta;
        let tail = if live % width == 0 {
            full
        } else {
            weights[..live % width].iter().fold(0, |sum, &w| sum ^ w)
        };
        let mut cs = [full, 0, 0];
        for group in 0..groups {
            for row in 0..rows {
                let len = width.min(live - row * width);
                let start = group * live + row * width;
                let end = start + len;
                let hi = start.min(h_b.len())..end.min(h_b.len());
                let [p, t, r] = simd::half_products(
                    &l_b[start..end],
                    &l_c[start..end],
                    &h_b[hi.clone()],
                    &h_c[hi],
                    &weights[..len],
                );
                let unit = if len == width { full } else { tail };
                let factor = factors[group * stride + row];
                cs = add(cs, scale([p ^ unit, p ^ t ^ r, r], factor));
            }
        }
        cs
    }

    /// Send coefficients of a single polynomial. Every transmitted entry
    /// receives a fresh committed pad in the caller, before the next draw.
    pub(super) fn message(
        &self,
        step: usize,
        block: &[u128],
        prefix: u128,
        chi: Triple,
    ) -> Message {
        let tree = scale(self.quadratic(step), self.weight);
        let tree_factor = self.factor(step, block);
        if let Some(&t) = block.get(step) {
            let chi = scale(chi, prefix);
            if step < self.shared || step >= self.depth() {
                // For padded blocks the tree is constant before this
                // factor. Its value remains present in the incoming claim.
                debug_assert_eq!(tree_factor.lo, 1 ^ t);
                debug_assert_eq!(tree_factor.delta, 1);
                return Message::Quadratic(Round::Equality(t).message(1, add(chi, tree)));
            }
            Message::Cubic(add(Affine::equality(t).times(chi), tree_factor.times(tree)))
        } else if step < self.depth() {
            // The block prefix was absorbed into F and D at the transition.
            Message::Cubic(add(chi, tree_factor.times(tree)))
        } else {
            // The wire kernel may omit the linear term, since this sum
            // has degree two and the current claim already determines it.
            Message::Quadratic(Round::Wire.message(1, add(chi, tree_factor.times(tree))))
        }
    }

    /// When the tree has one axis left after the Keccak terminal, only
    /// the child selector remains. Its masked quadratic has two entries.
    pub(super) fn last_selector(&self, step: usize) -> (Round, Message) {
        assert_eq!(step, self.previous.len());
        let round = Round::Selector(self.beta);
        let cs = scale(self.quadratic(step), self.weight);
        (round, Message::Quadratic(round.message(1, cs)))
    }

    pub(super) fn fold(&mut self, step: usize, block: &[u128], r: u128) {
        self.weight = mul(self.weight, self.factor(step, block).at(r));
        let depth = self.depth();
        if step < depth {
            if let Some((b, c)) = &mut self.data {
                let (span, groups) = Self::shape(depth, step, b.len());
                simd::fold_halves(b, span * groups, r);
                simd::fold_halves(c, span * groups, r);
            }
        }
    }

    pub(super) fn terminal(self) -> (u128, Triple) {
        let values = self.data.map_or([0; 3], |(b, c)| {
            assert_eq!((b.len(), c.len()), (1, 1));
            [0, b[0], c[0]]
        });
        (self.weight, values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stream() -> impl FnMut() -> u128 {
        let mut seed = 0x614f531ce6b1d4a12fac899e6775872du128;
        move || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 43;
            seed
        }
    }

    fn interpolate(a: u128, b: u128, x: u128) -> u128 {
        a ^ mul(x, a ^ b)
    }

    #[test]
    fn full_wire_polynomial_matches_direct_product() {
        let mut next = stream();
        let mut values = |n: usize| (0..n).map(|_| next()).collect::<Vec<_>>();
        for n in [2, 4, 8, 16, 2048] {
            let (f, d, g) = (values(n), values(n), values(n));
            let [p, _, s] = simd::wire_quadratic(&f, &d, &g);
            let q = wire_linear(&f, &d, &g, [p, 0, s]);
            for r in [0, 1, values(1)[0]] {
                let mut expected = 0;
                for i in (0..n).step_by(2) {
                    let fold = |v: &[u128]| interpolate(v[i], v[i + 1], r);
                    expected ^= fold(&f) ^ mul(fold(&d), fold(&g));
                }
                assert_eq!(p ^ mul(r, q ^ mul(r, s)), expected);
            }
        }
    }

    #[test]
    fn selector_last_coordinates_restore_unit_suffixes() {
        for depth in [8, 17, 21] {
            let width = (1 << depth) / TREE_COUNT;
            let live = width - 3;
            let v: Vec<_> = (2..(live * T) as u128 + 2).collect();
            let full = high_first(&v, depth);
            for (i, &x) in full.iter().enumerate() {
                let natural = (0..depth).fold(0, |j, b| 2 * j + ((i >> b) & 1));
                let offset = natural % width;
                let t = natural / width;
                let expected = if t < T && offset < live {
                    v[t * live + offset]
                } else {
                    1
                };
                assert_eq!(x, expected);
            }
        }
    }

    /// Differential test against materialized unit tails and full axis
    /// reversal. Include partially filled trees and truncated SIMD groups.
    #[test]
    fn streamed_axes_match_dense_reversal() {
        let mut next = stream();
        for depth in [8, 11, 14] {
            let width = (1 << depth) / TREE_COUNT;
            for live in [width / 4 + 1, width / 2, width - 3, width] {
                let n = live * T;
                let b = (0..n).map(|_| next()).collect::<Vec<_>>();
                let c = (0..n).map(|_| next()).collect::<Vec<_>>();
                let mut dense_b = high_first(&b, depth);
                let mut dense_c = high_first(&c, depth);
                let prev = (1..depth).map(|_| next()).collect::<Vec<_>>();
                let beta = next();
                let mut state = Partner::new(prev.clone(), beta, 0, 1, Some((b, c)));
                for step in 0..depth {
                    let expected = if step + 1 == depth {
                        simd::tree_cubic(&dense_b, &dense_c, &[1], 1, 0)
                    } else {
                        let weights = simd::tensor(&prev[step + 1..], None);
                        let (bl, br) = dense_b.split_at(dense_b.len() / 2);
                        let (cl, cr) = dense_c.split_at(dense_c.len() / 2);
                        add(
                            simd::tree_cubic(bl, cl, &weights, 1, 0),
                            scale(simd::tree_cubic(br, cr, &weights, 1, 0), beta),
                        )
                    };
                    assert_eq!(
                        state.quadratic(step),
                        expected,
                        "depth={depth}, live={live}, step={step}"
                    );
                    let r = next();
                    state.fold(step, &[], r);
                    simd::fold(&mut dense_b, r);
                    simd::fold(&mut dense_c, r);
                }
                assert_eq!(state.data.unwrap(), (dense_b, dense_c));
            }
        }
    }

    /// Evaluate one tree round without reordering or tensor/SIMD helpers.
    /// The current variable is the high bit. The selector stays at bit 0.
    fn reference_tree(
        b: &[u128],
        c: &[u128],
        previous: &[u128],
        beta: u128,
        step: usize,
        x: u128,
    ) -> u128 {
        let half = b.len() / 2;
        let mut result = 0;
        for i in 0..half {
            let mut weight = if half == 1 {
                interpolate(1, beta, x)
            } else {
                let selector = if i & 1 == 0 { 1 } else { beta };
                mul(selector, 1 ^ previous[step] ^ x)
            };
            for (j, &t) in previous.iter().enumerate().skip(step + 1) {
                let bit = previous.len() - j;
                weight = mul(weight, if (i >> bit) & 1 == 0 { 1 ^ t } else { t });
            }
            let left = interpolate(b[i], b[i + half], x);
            let right = interpolate(c[i], c[i + half], x);
            result ^= mul(weight, mul(left, right));
        }
        result
    }

    /// Compare the compressed message with exhaustive summation in natural
    /// order. Include endpoint and zero-weight challenges, selector 0/1,
    /// the block-to-wire transition and all padded dimensions.
    #[test]
    fn mixed_rounds_match_natural_order() {
        let mut next = stream();
        for depth in 1..=12usize {
            for shared in [0, (depth - 1).min(BLOCK_AXES)] {
                for mode in 0..4 {
                    let mut block: [u128; BLOCK_AXES] = std::array::from_fn(|_| next());
                    let mut previous: Vec<_> = (1..depth).map(|_| next()).collect();
                    if mode == 0 {
                        block.fill(0);
                    }
                    if mode == 1 {
                        block.fill(1);
                    }
                    let common = shared;
                    previous[..common].copy_from_slice(&block[..common]);
                    let beta = if mode < 2 { mode as u128 } else { next() };
                    let mut b: Vec<_> = (0..1 << depth).map(|_| next()).collect();
                    let mut c: Vec<_> = (0..1 << depth).map(|_| next()).collect();
                    let mut weight = next();
                    let mut prefix = 1;
                    let mut partner = Partner::new(
                        previous.clone(),
                        beta,
                        shared,
                        weight,
                        Some((b.clone(), c.clone())),
                    );
                    let mut verifier = Partner::new(previous.clone(), beta, shared, weight, None);
                    for step in 0..BLOCK_AXES + 11 {
                        let [p, q, s] = [next(), next(), next()];
                        let r = if mode < 2 { mode as u128 } else { next() };
                        let round = if step < BLOCK_AXES {
                            Round::Equality(block[step])
                        } else {
                            Round::Wire
                        };
                        let eval = |x: u128| {
                            let chi = p ^ mul(x, q ^ mul(s, x));
                            let chi = if step < BLOCK_AXES {
                                mul(prefix, mul(1 ^ block[step] ^ x, chi))
                            } else {
                                chi
                            };
                            let tree = if step < depth {
                                reference_tree(&b, &c, &previous, beta, step, x)
                            } else {
                                let padding = 1 ^ block.get(step).copied().unwrap_or(0) ^ x;
                                mul(mul(b[0], c[0]), padding)
                            };
                            chi ^ mul(tree, weight)
                        };
                        let claim = eval(0) ^ eval(1);
                        let cs = [
                            p,
                            if step >= BLOCK_AXES && step >= depth {
                                0
                            } else {
                                q
                            },
                            s,
                        ];
                        let message = partner.message(step, &block, prefix, cs);
                        let replay = verifier.message(step, &block, prefix, [0; 3]);
                        let expected_cubic = step >= shared && step < depth;
                        assert_eq!(matches!(replay, Message::Cubic(_)), expected_cubic);
                        let actual = match message {
                            Message::Quadratic([m, n]) => {
                                assert!(!expected_cubic);
                                let [a, d, e, _] = round.coefficients(r);
                                mul(a, claim) ^ mul(d, m) ^ mul(e, n)
                            }
                            Message::Cubic([m, n, l]) => {
                                assert!(expected_cubic);
                                let [a, d, e, f] = cubic_weights(r);
                                mul(a, claim) ^ mul(d, m) ^ mul(e, n) ^ mul(f, l)
                            }
                        };
                        assert_eq!(actual, eval(r), "depth={depth} step={step} shared={shared}");
                        partner.fold(step, &block, r);
                        verifier.fold(step, &block, r);
                        if step < BLOCK_AXES {
                            prefix = mul(prefix, 1 ^ block[step] ^ r);
                        }
                        let factor = if step < previous.len() {
                            1 ^ previous[step] ^ r
                        } else if step == previous.len() {
                            interpolate(1, beta, r)
                        } else {
                            1 ^ block.get(step).copied().unwrap_or(0) ^ r
                        };
                        weight = mul(weight, factor);
                        if step < depth {
                            for v in [&mut b, &mut c] {
                                let half = v.len() / 2;
                                for i in 0..half {
                                    v[i] = interpolate(v[i], v[i + half], r);
                                }
                                v.truncate(half);
                            }
                        }
                    }
                    assert_eq!(partner.terminal(), (weight, [0, b[0], c[0]]));
                    assert_eq!(verifier.terminal(), (weight, [0; 3]));
                }
            }
        }
    }
}
