//! Two public modular inner products checked as binary-field product trees.
//!
//! For one projection, write the integer sum as y + Q*k. A data leaf contributes
//! g^(c_i*b_i) and the last h active leaves contribute g^(-Q*k), where g = X in
//! GF(2^128) with modulus X^128 + X^7 + X^2 + X + 1. Both integer sides are
//! below 2^83, hence equality of powers of this primitive element is exact.
//! The caller must bind the bits and 2*h fresh, independent OTP bits before
//! sampling the public projections. Never reuse pads between proofs.

use crate::mul;
use std::sync::OnceLock;

pub const L: usize = 128 + super::keccak::OUT * 8 + super::lattice::SUFFIX;
// The active bits determine the depth. The assertion below also checks
// that the same tree has room for its masked quotient.
pub const H: usize = L.next_power_of_two().ilog2() as usize;
pub const N: usize = 1 << H;
pub const Q: u64 = 0xffff_ffff_0000_0001;
const ORDER: u128 = u128::MAX;
const _: () = assert!(L + H <= N && (N as u128) * (Q as u128) < (1u128 << 83));

const R2A_LEN: usize = super::lattice::server::WITNESS;

fn server_len(l: usize) -> bool {
    #[cfg(feature = "binding-rows")]
    if l == super::lattice::server::KEY_WITNESS {
        return true;
    }
    l == R2A_LEN
}

/// Mask width is distinct from tree depth: R2A uses 18 bits at depth 17.
pub fn carry(l: usize) -> usize {
    if server_len(l) {
        18
    } else {
        H
    }
}

pub fn width(l: usize) -> usize {
    (l + carry(l)).next_power_of_two()
}

/// Public response: the two little-endian h-bit quotients XORed with their pads.
/// No field reduction is performed on malformed encodings.
pub fn mask(c: &[[u64; 2]], y: [u64; 2], bits: &[u8], otp: &[u8]) -> Result<[u32; 2], String> {
    let l = c.len();
    let h = carry(l);
    if (l != L && !server_len(l)) || bits.len() != l || otp.len() != 2 * h {
        return Err("wrong projection, witness or pad length".into());
    }
    if y.iter().any(|&z| z >= Q) {
        return Err("noncanonical target".into());
    }
    let mut sums = [0u128; 2];
    for (&row, &bit) in c.iter().zip(bits) {
        if bit > 1 || row[0] >= Q || row[1] >= Q {
            return Err("nonbinary witness or noncanonical coefficient".into());
        }
        for t in 0..2 {
            sums[t] += row[t] as u128 * bit as u128;
        }
    }
    let mut msg = [0u32; 2];
    for t in 0..2 {
        let q = Q as u128;
        if sums[t] % q != y[t] as u128 {
            return Err("unsatisfied modular inner product".into());
        }
        // Even the sum l*(Q-1) gives a quotient < l < 2^h.
        let mut word = (sums[t] / q) as u32;
        for j in 0..h {
            let bit = otp[t * h + j];
            if bit > 1 {
                return Err("nonbinary pad".into());
            }
            word ^= (bit as u32) << j;
        }
        msg[t] = word;
    }
    Ok(msg)
}

fn pow_g(mut exponent: u128) -> u128 {
    let (mut a, mut result) = (2u128, 1u128);
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = mul(result, a);
        }
        a = mul(a, a);
        exponent >>= 1;
    }
    result
}

pub fn roots(y: [u64; 2]) -> [u128; 2] {
    y.map(|z| pow_g(z as u128))
}

// All inputs to exponentiation here are public. Use 32 KiB of shared fixed-base
// powers for arbitrary weights; avoid a full exponentiation for each bit.
fn powers() -> &'static [u128] {
    static TABLE: OnceLock<Box<[u128]>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = vec![1u128; 8 * 256];
        for (i, row) in table.chunks_exact_mut(256).enumerate() {
            let step = pow_g(1u128 << (8 * i));
            for b in 1..256 {
                row[b] = mul(row[b - 1], step);
            }
        }
        table.into_boxed_slice()
    })
}

#[inline]
fn lookup_g(table: &[u128], e: u64) -> u128 {
    let bytes = e.to_le_bytes();
    let mut a = table[bytes[0] as usize];
    for i in 1..8 {
        a = mul(a, table[i * 256 + bytes[i] as usize]);
    }
    a
}

/// Store the two linear coefficients for each active index only.
/// Data leaf constants and all padded leaves are one. Both carry
/// columns are tiny and use the public masked quotient.
pub(super) struct Leaves {
    pub data: [Vec<u128>; 2],
    pub carry: Vec<(u128, u128)>,
}

pub(super) fn compact(
    c: &[[u64; 2]],
    msg: [u32; 2],
    fast: impl Fn(&[[u64; 2]], usize, &[u128]) -> Option<Vec<u128>>,
) -> Result<Leaves, String> {
    let l = c.len();
    let h = carry(l);
    if (l != L && !server_len(l)) || msg.iter().any(|&v| v >= 1 << h) {
        return Err("wrong projection length or oversized masked quotient".into());
    }
    if c.iter().any(|&v| v[0] >= Q || v[1] >= Q) {
        return Err("noncanonical coefficient".into());
    }
    let mut data = [Vec::new(), Vec::new()];
    let table = powers();
    let minus_q = pow_g(ORDER - Q as u128);
    let mut masks = Vec::with_capacity(2 * h);
    for t in 0..2 {
        if let Some(v) = fast(c, t, table) {
            data[t] = v;
        } else {
            let dst = &mut data[t];
            dst.reserve(l);
            let (mut prior, mut value) = (0u64, 1u128);
            for row in c {
                let w = row[t];
                let carry = prior >= Q - prior;
                let next = prior.wrapping_mul(2).wrapping_sub(Q * carry as u64);
                value = if w == next {
                    let square = mul(value, value);
                    if carry {
                        mul(square, minus_q)
                    } else {
                        square
                    }
                } else if w == prior {
                    value
                } else {
                    lookup_g(table, w)
                };
                dst.push(value ^ 1);
                prior = w;
            }
        }
        let mut power = minus_q;
        for j in 0..h {
            masks.push((if msg[t] & (1 << j) == 0 { 1 } else { power }, power ^ 1));
            power = mul(power, power);
        }
    }
    Ok(Leaves { data, carry: masks })
}

#[cfg(test)]
/// Return (constant, linear) for each public leaf. The t-th contiguous tree
/// reads the same l data bits and its own h pad bits. Empty leaves equal one.
pub fn leaves(c: &[[u64; 2]], msg: [u32; 2]) -> Result<Vec<(u128, u128)>, String> {
    let l = c.len();
    let h = carry(l);
    if (l != L && !server_len(l)) || msg.iter().any(|&word| word >= 1 << h) {
        return Err("wrong projection length or oversized masked quotient".into());
    }
    let n = width(l);
    let table = powers();
    let minus_q = pow_g(ORDER - Q as u128);
    let mut out = vec![(1, 0); 2 * n];
    for (t, tree) in out.chunks_exact_mut(n).enumerate() {
        let (mut prior, mut value) = (0u64, 1u128);
        for (row, dst) in c.iter().zip(&mut tree[..l]) {
            let weight = row[t];
            if weight >= Q {
                return Err("noncanonical coefficient".into());
            }
            // Consecutive bit weights within a SHAKE word double modulo Q.
            // The recurrence is optional and is checked on every public weight.
            let carry = prior >= Q - prior;
            let doubled = prior.wrapping_mul(2).wrapping_sub(Q * carry as u64);
            value = if weight == doubled {
                let square = mul(value, value);
                if carry {
                    mul(square, minus_q)
                } else {
                    square
                }
            } else if weight == prior {
                value
            } else {
                lookup_g(table, weight)
            };
            *dst = (1, value ^ 1);
            prior = weight;
        }
        let mut power = minus_q;
        for j in 0..h {
            // k_j = msg_j XOR otp_j. Swapping the two possible evaluations
            // changes only the affine constant in characteristic two.
            let constant = if msg[t] & (1 << j) == 0 { 1 } else { power };
            tree[l + j] = (constant, power ^ 1);
            power = mul(power, power);
        }
    }
    Ok(out)
}

// Store only the public prefix that can differ from one, separately
// for each of the two coefficient projections. The amount of padding
// never depends on the witness.
pub(super) fn trimmed_columns(leaves: &Leaves, bits: &[u8], otp: &[u8]) -> (Vec<u128>, Vec<u128>) {
    let l = bits.len();
    assert!(l == L || server_len(l));
    let h = carry(l);
    let n = (l + h).next_multiple_of(8192);
    assert!(n <= width(l));
    assert_eq!(otp.len(), 2 * h);
    let mut even = Vec::with_capacity(n);
    let mut odd = Vec::with_capacity(n);
    for (t, row) in leaves.data.iter().enumerate() {
        assert_eq!(l, row.len());
        for (pair, v) in row.chunks_exact(2).zip(bits.chunks_exact(2)) {
            even.push(1 ^ (pair[0] & 0u128.wrapping_sub(v[0] as u128)));
            odd.push(1 ^ (pair[1] & 0u128.wrapping_sub(v[1] as u128)));
        }
        for j in 0..h {
            let (a, b) = leaves.carry[t * h + j];
            let value = a ^ (b & 0u128.wrapping_sub(otp[t * h + j] as u128));
            if j % 2 == 0 {
                even.push(value);
            } else {
                odd.push(value);
            }
        }
        even.resize((t + 1) * n / 2, 1);
        odd.resize((t + 1) * n / 2, 1);
    }
    (even, odd)
}

// Each coordinate only needs its active prefix, rounded to a public
// multiple of 8192. Both prefixes remain aligned through the early
// folds. Once the dense length reaches 4096, restore the two unit tails.
pub(super) fn restore_columns(b: &mut Vec<u128>, c: &mut Vec<u128>, dense: usize) {
    if dense == 4096 && b.len() != dense {
        assert_eq!(b.len(), c.len());
        let half = b.len() / 2;
        for v in [b, c] {
            v.resize(dense, 1);
            v.copy_within(half..2 * half, dense / 2);
            v[half..dense / 2].fill(1);
        }
    }
}

#[cfg(test)]
/// Prover-side values, starting at the leaves and ending in two roots.
/// Inputs are the validated witness and pads from mask().
pub fn levels(leaves: &[(u128, u128)], bits: &[u8], otp: &[u8]) -> Vec<Vec<u128>> {
    let l = bits.len();
    assert!(l == L || server_len(l));
    let h = carry(l);
    let n = width(l);
    let depth = n.ilog2() as usize;
    assert_eq!(leaves.len(), 2 * n);
    assert_eq!(otp.len(), 2 * h);
    let mut base = Vec::with_capacity(2 * n);
    for (t, tree) in leaves.chunks_exact(n).enumerate() {
        let inputs = bits.iter().chain(&otp[t * h..(t + 1) * h]);
        for (&(a, b), &v) in tree.iter().zip(inputs) {
            assert!(v <= 1);
            base.push(a ^ (b & 0u128.wrapping_sub(v as u128)));
        }
        base.extend(tree[l + h..].iter().map(|&(a, _)| a));
    }
    let mut result = Vec::with_capacity(depth + 1);
    result.push(base);
    for j in 0..depth {
        let next = result[j].chunks_exact(2).map(|p| mul(p[0], p[1])).collect();
        result.push(next);
    }
    result
}

/// Contract the tensor [1, beta] times the equality table of the
/// previous point against the current sumcheck point. In characteristic
/// two (1+x)(1+y)+xy = 1+x+y. The paired dimension is least significant.
pub(super) fn terminal_weight(previous: &[u128], beta: u128, point: &[u128]) -> u128 {
    assert_eq!(point.len(), previous.len() + 1);
    previous
        .iter()
        .zip(&point[1..])
        .fold(1 ^ mul(1 ^ beta, point[0]), |w, (&a, &b)| mul(w, 1 ^ a ^ b))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_generator() {
        let factors = [
            3u128,
            5,
            17,
            257,
            641,
            65537,
            6700417,
            274177,
            67280421310721,
        ];
        assert_eq!(factors.iter().product::<u128>(), ORDER);
        assert_eq!(pow_g(ORDER), 1);
        for p in factors {
            assert_ne!(pow_g(ORDER / p), 1);
        }
    }

    #[test]
    fn honest_and_altered() {
        // Both honest quotients exercise bit H-1; keep the two roots distinct.
        let mut c = vec![[Q - 1, Q - 3]; L];
        let mut bits = vec![1u8; L];
        let otp: Vec<_> = (0..2 * H).map(|i| (i % 2) as u8).collect();
        for i in 0..96 {
            c[i] = [
                ((123u128 << i) % Q as u128) as u64,
                ((99u128 << i) % Q as u128) as u64,
            ];
            bits[i] = (i % 3 != 0) as u8;
        }
        let sums: [u128; 2] = std::array::from_fn(|t| {
            c.iter()
                .zip(&bits)
                .map(|(r, &b)| r[t] as u128 * b as u128)
                .sum()
        });
        let y = sums.map(|s| (s % Q as u128) as u64);
        assert_ne!(y[0], y[1]);
        let msg = mask(&c, y, &bits, &otp).unwrap();
        let pub_leaves = leaves(&c, msg).unwrap();
        for t in 0..2 {
            for i in 0..96 {
                assert_eq!(pub_leaves[t * N + i], (1, pow_g(c[i][t] as u128) ^ 1));
            }
        }
        let layers = levels(&pub_leaves, &bits, &otp);
        let sparse = compact(&c, msg, crate::simd::power_rows).unwrap();
        for t in 0..2 {
            assert!(sparse.data[t]
                .iter()
                .enumerate()
                .all(|(i, &v)| (1, v) == pub_leaves[t * N + i]));
            assert_eq!(
                &sparse.carry[t * H..(t + 1) * H],
                &pub_leaves[t * N + L..t * N + L + H]
            );
        }
        let (mut left, mut right) = trimmed_columns(&sparse, &bits, &otp);
        for layer in &layers[..H] {
            let half = left.len() / 2;
            for (t, full) in layer.chunks_exact(layer.len() / 2).enumerate() {
                assert!(left[t * half..(t + 1) * half]
                    .iter()
                    .eq(full[..2 * half].iter().step_by(2)));
                assert!(right[t * half..(t + 1) * half]
                    .iter()
                    .eq(full[..2 * half].iter().skip(1).step_by(2)));
                assert!(full[2 * half..].iter().all(|&v| v == 1));
            }
            (left, right) = crate::simd::pair_products(&left, &right);
            restore_columns(&mut left, &mut right, layer.len() / 4);
        }
        assert_eq!([left[0], right[0]], roots(y));
        assert_eq!(layers.len(), H + 1);
        for (i, layer) in layers.iter().enumerate() {
            assert_eq!(layer.len(), (2 * N) >> i);
        }
        assert_eq!(layers[H], roots(y));

        for t in 0..2 {
            let last = t * N + L + H - 1;

            assert_eq!(layers[0][last + 1], 1);
            assert_eq!(
                layers[1][last / 2],
                mul(layers[0][last & !1], layers[0][last | 1])
            );
            assert_eq!(pub_leaves[(t + 1) * N - 1], (1, 0));
        }
        drop(layers);
        bits[L - 1] = 0;
        assert!(mask(&c, y, &bits, &otp).is_err());
        assert_ne!(levels(&pub_leaves, &bits, &otp)[H], roots(y));
        bits[L - 1] = 1;
        let mut bad = msg;
        bad[1] ^= 1 << (H - 1);
        let changed = levels(&leaves(&c, bad).unwrap(), &bits, &otp);
        assert_eq!(changed[H][0], roots(y)[0]);
        assert_ne!(changed[H][1], roots(y)[1]);
    }

    #[test]
    fn r2a_depth_is_independent_of_carry_width() {
        assert_eq!((width(L), carry(L)), (N, H));
        let l = R2A_LEN;
        let n = width(l);
        let depth = if cfg!(feature = "binding-rows") {
            16
        } else {
            17
        };
        assert_eq!((n, carry(l)), (1 << depth, 18));
        let c = vec![[Q - 1, 7]; l];
        let bits = vec![1u8; l];
        let mut otp = [0u8; 36];
        otp[17] = 1;
        otp[18] = 1;
        let y = [Q - l as u64, 7 * l as u64];
        let msg = mask(&c, y, &bits, &otp).unwrap();
        assert_eq!(msg, [((l - 1) as u32) ^ (1 << 17), 1]);
        assert!(mask(&c, y, &bits, &[0; 34]).is_err());
        assert!(leaves(&c, [1 << 18, 0]).is_err());
        let public = leaves(&c, msg).unwrap();
        assert_eq!(public.len(), 2 * n);
        assert_eq!(public[l + 18], (1, 0));
        let layers = levels(&public, &bits, &otp);
        assert_eq!(layers.len(), depth + 1);
        assert_eq!(layers[depth], roots(y));
        otp[17] ^= 1;
        let wrong = levels(&public, &bits, &otp);
        assert_ne!(wrong[depth][0], layers[depth][0]);
        assert_eq!(wrong[depth][1], layers[depth][1]);
    }

    #[test]
    fn invalid_inputs() {
        let mut c = vec![[0, 0]; L];
        let mut bits = vec![0; L];
        let mut otp = [0; 2 * H];
        assert!(leaves(&c, [0, 1 << H]).is_err());
        assert!(leaves(&c[..L - 1], [0, 0]).is_err());
        assert!(mask(&c, [0, 0], &bits, &otp[..2 * H - 1]).is_err());
        assert!(mask(&c, [0, Q], &bits, &otp).is_err());
        otp[H] = 2;
        assert!(mask(&c, [0, 0], &bits, &otp).is_err());
        otp[H] = 0;
        bits[0] = 2;
        assert!(mask(&c, [0, 0], &bits, &otp).is_err());
        bits[0] = 0;
        c[0][0] = Q;
        assert!(mask(&c, [0, 0], &bits, &otp).is_err());
        assert!(leaves(&c, [0, 0]).is_err());
    }
}

#[test]
fn tensor_contraction_matches_dense_folds() {
    for d in 0..=12 {
        let mut seed = 0xd867f12348a3ec613f7a5c0214b00941u128;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 43;
            seed
        };
        let previous: Vec<_> = (0..d).map(|_| next()).collect();
        let point: Vec<_> = (0..=d).map(|_| next()).collect();
        for beta in [0, 1, next()] {
            let mut weights = vec![1, beta];
            for &x in &previous {
                let n = weights.len();
                for i in 0..n {
                    let y = mul(weights[i], x);
                    weights[i] ^= y;
                    weights.push(y);
                }
            }
            assert_eq!(weights.iter().fold(0, |a, b| a ^ b), 1 ^ beta);
            for &x in &point {
                weights = weights
                    .chunks_exact(2)
                    .map(|p| p[0] ^ mul(x, p[0] ^ p[1]))
                    .collect();
            }
            assert_eq!(weights, [terminal_weight(&previous, beta, &point)]);
        }
    }
}
