//! Exercise the production kernels without enabling Longfellow's own
//! test-only constructors. The full prover and verifier run in the CLI.
#![allow(dead_code)]
use longfellow_zk::qfrs::PolygeroConfig;
use longfellow_zk::{mul, xof};

type Res<T> = Result<T, String>;
use layout::Role;

mod gkr;
#[path = "../src/keccak.rs"]
mod keccak;
#[path = "../src/layout.rs"]
mod layout;
#[path = "../src/packkern.rs"]
mod packkern;
#[path = "../src/params.rs"]
mod params;
#[path = "../src/tree.rs"]
mod tree;

// Synthetic projection columns let the product-tree tests exercise a known
// congruence independently of the protocol's ring-to-column conversion.
struct Column {
    q: u64,
    coeff: Vec<u64>,
    indices: std::sync::Arc<Vec<usize>>,
    target: u64,
}

#[test]
fn binary_field_matches_shift_and_reduce() {
    let mut z = 0xaf359cbd05be_83873559abdbfdu128;
    for _ in 0..512 {
        let a = z;
        z = z.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(61);
        let (mut x, mut b, mut out) = (a, z, 0);
        for _ in 0..128 {
            if b & 1 != 0 {
                out ^= x;
            }
            b >>= 1;
            x = (x << 1) ^ if x >> 127 != 0 { 0x87 } else { 0 };
        }
        assert_eq!(out, mul(a, z));
    }
}

#[test]
fn profile_sizes_match_mask_allocation() {
    for role in [Role::Client, Role::Server] {
        let (words, config) = role.profile();
        assert_eq!(words, role.bits().div_ceil(128) + role.pads() + 131);
        assert_eq!(config.t, 50);
        assert_eq!(role.bits() - role.otp(), params::T * role.depth());
        assert_eq!(
            role.pads() + 1,
            role.messages() + role.depth() + role.keccak_layers()
        );
    }
}
