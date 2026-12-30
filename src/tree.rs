//! Section 4.3. Each column is a modular inner product. In GF(2^128), a
//! data bit b contributes g^(c*b) to its tree and a masked carry contributes
//! g^(-q*carry). The target is g^H. All columns share one committed witness.
use super::{
    layout::{Role, TREE_COUNT},
    params::{LIMBS, QS, T},
    Column, Res,
};
use crate::mul;
use std::sync::OnceLock;

const ORDER: u128 = u128::MAX;
pub(super) fn modulus(t: usize) -> u64 {
    QS[t / (T / LIMBS)]
}

pub(super) fn validate(columns: &[Column], role: Role) -> Res<()> {
    if columns.len() != T || T * role.depth() > 128 {
        return Err("wrong projection count".into());
    }
    for (t, c) in columns.iter().enumerate() {
        if c.q != modulus(t)
            || c.target >= c.q
            || c.coeff.len() != c.indices.len()
            || c.coeff.is_empty()
            || c.coeff.len() + role.depth() > 1 << role.depth()
            || c.coeff.iter().any(|&v| v >= c.q)
            || c.indices.iter().any(|&i| i >= role.otp())
        {
            return Err("invalid projection column".into());
        }
    }
    Ok(())
}

/// Only after commitment and projection are the carries known. Each uses
/// D independent precommitted mask bits. Their packed order is limb-major.
pub(super) fn mask(columns: &[Column], bits: &[u8], role: Role) -> Res<u128> {
    if bits.len() != role.bits() || bits.iter().any(|&x| x > 1) {
        return Err("invalid binary witness".into());
    }
    let mut message = 0;
    let h = role.depth();
    for (t, c) in columns.iter().enumerate() {
        let sum = c
            .coeff
            .iter()
            .zip(c.indices.iter())
            .fold(0u128, |s, (&v, &i)| {
                s + (v & 0u64.wrapping_sub(bits[i] as u64)) as u128
            });
        if sum % c.q as u128 != c.target as u128 {
            return Err(format!("unsatisfied modular inner product {t}"));
        }
        let mut word = sum / c.q as u128;
        for j in 0..h {
            word ^= (bits[role.otp() + t * h + j] as u128) << j;
        }
        message |= word << (t * h);
    }
    Ok(message)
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

pub(super) fn roots(columns: &[Column]) -> [u128; TREE_COUNT] {
    std::array::from_fn(|i| columns.get(i).map_or(1, |c| pow_g(c.target as u128)))
}

// A common table of public fixed-base powers for all prime factors.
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

fn scalar_powers(coeff: &[u64], table: &[u128]) -> Vec<u128> {
    coeff
        .iter()
        .map(|w| {
            let bytes = w.to_le_bytes();
            let mut power = table[bytes[0] as usize];
            for i in 1..8 {
                power = mul(power, table[256 * i + bytes[i] as usize]);
            }
            power ^ 1
        })
        .collect()
}

pub(super) struct Leaves {
    pub data: Vec<u128>,
    pub indices: std::sync::Arc<Vec<usize>>,
    pub carry: Vec<(u128, u128)>,
}

pub(super) fn compact(
    columns: Vec<Column>,
    msg: u128,
    role: Role,
    fast: impl Fn(&[u64], &[u128], u64, u128) -> Option<Vec<u128>>,
) -> Res<Vec<Leaves>> {
    let h = role.depth();
    if msg >> (T * h) != 0 {
        return Err("noncanonical masked carries".into());
    }
    let table = powers();
    Ok(columns
        .into_iter()
        .enumerate()
        .map(|(t, c)| {
            let mut power = pow_g(ORDER - c.q as u128);
            let data =
                fast(&c.coeff, table, c.q, power).unwrap_or_else(|| scalar_powers(&c.coeff, table));
            let mut carry = Vec::with_capacity(h);
            for j in 0..h {
                let masked = (msg >> (t * h + j)) & 1;
                carry.push((if masked == 0 { 1 } else { power }, power ^ 1));
                power = mul(power, power);
            }
            Leaves {
                data,
                indices: c.indices,
                carry,
            }
        })
        .collect())
}

/// Materialize only the live prefix of each tree. Omitted suffixes and
/// padded trees contain ones. Public lengths determine all allocations.
pub(super) fn trimmed_columns(
    leaves: &[Leaves],
    bits: &[u8],
    role: Role,
) -> (Vec<u128>, Vec<u128>) {
    let h = role.depth();
    let max_len = leaves.iter().map(|l| l.data.len()).max().unwrap();
    let stride = (max_len + h).next_multiple_of(8192) / 2;
    let mut left = Vec::with_capacity(T * stride);
    let mut right = Vec::with_capacity(T * stride);
    for (t, leaf) in leaves.iter().enumerate() {
        // Materialize adjacent siblings together. The only initialization
        // needed beyond this pass is for the public unit tail.
        let bit_mask = |idx: usize| 0u128.wrapping_sub(bits[idx] as u128);
        for (pair, positions) in leaf.data.chunks_exact(2).zip(leaf.indices.chunks_exact(2)) {
            left.push(1 ^ (pair[0] & bit_mask(positions[0])));
            right.push(1 ^ (pair[1] & bit_mask(positions[1])));
        }
        let n = leaf.data.len();
        if n % 2 != 0 {
            left.push(1 ^ (leaf.data[n - 1] & bit_mask(leaf.indices[n - 1])));
        }
        for (j, &(a, b)) in leaf.carry.iter().enumerate() {
            let v = a ^ (b & bit_mask(role.otp() + t * h + j));
            if (n + j) % 2 == 0 {
                left.push(v);
            } else {
                right.push(v);
            }
        }
        left.resize((t + 1) * stride, 1);
        right.resize((t + 1) * stride, 1);
    }
    (left, right)
}

/// Once the dense prefix is small, restore the unit tails before the
/// per-tree strides cease to be divisible by two.
pub(super) fn restore_columns(b: &mut Vec<u128>, c: &mut Vec<u128>, dense: usize) {
    if dense == TREE_COUNT * 2048 && b.len() != dense {
        assert_eq!(b.len(), c.len());
        let stride = b.len() / T;
        for v in [b, c] {
            v.resize(dense, 1);
            for i in (0..T).rev() {
                let pos = i * 2048;
                v.copy_within(i * stride..(i + 1) * stride, pos);
                v[pos + stride..pos + 2048].fill(1);
            }
        }
    }
}

/// The standalone sumcheck reads the child selector first. Remaining
/// coordinates have equality weights at the previous layer's point.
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
    fn masked_products_include_each_live_tree_and_unit_padding() {
        let role = Role::Server;
        let mut bits = vec![0; role.bits()];
        for (i, bit) in bits.iter_mut().enumerate() {
            *bit = (i % 3 != 0) as u8;
        }
        let mut columns: Vec<_> = (0..T)
            .map(|t| {
                let q = modulus(t);
                Column {
                    q,
                    target: q - 3,
                    coeff: vec![q - 1, q - 2, 7],
                    indices: std::sync::Arc::new(vec![1, 2, 3]),
                }
            })
            .collect();
        validate(&columns, role).unwrap();
        let msg = mask(&columns, &bits, role).unwrap();
        columns[0].target -= 1;
        assert!(mask(&columns, &bits, role).is_err());
        columns[0].target += 1;
        let roots = roots(&columns);
        let leaves = compact(columns, msg, role, |_, _, _, _| None).unwrap();
        let (b, c) = trimmed_columns(&leaves, &bits, role);
        for t in 0..T {
            let start = t * b.len() / T;
            let value = (start..start + b.len() / T).fold(1, |v, i| mul(v, mul(b[i], c[i])));
            assert_eq!(value, roots[t]);
        }
        assert!(roots[T..].iter().all(|&v| v == 1));
    }
}
