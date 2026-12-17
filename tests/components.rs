//! Run the component tests with the production arithmetic and XOF.
//! The dependency's own test-only proof constructors are never enabled.
use longfellow_zk::{mul, random, xof};
#[path = "../src/keccak.rs"]
mod keccak;
#[path = "../src/lattice.rs"]
mod lattice;
#[path = "../src/tree.rs"]
mod tree;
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

#[path = "../src/first.rs"]
mod first;
#[path = "../src/simd.rs"]
mod simd;

#[path = "../src/dense.rs"]
mod dense;

#[path = "../src/packkern.rs"]
mod packkern;

#[path = "../src/layout.rs"]
mod layout;

#[test]
fn proof_shapes_match_the_compact_codec() {
    use layout::Role::{Client, Server};
    // Constants here are wire-format regression vectors, deliberately
    // independent of the formulas used by the prover and verifier.
    let expected = if cfg!(feature = "mds") {
        (216_640, 1_447, 1_406)
    } else {
        (298_112, 1_489, 1_447)
    };
    assert_eq!(
        (Client.active(), Client.pads(), Client.messages()),
        expected
    );
    assert_eq!(
        (Server.active(), Server.pads(), Server.messages()),
        (72_192, 374, 358)
    );
    for role in [Client, Server] {
        assert_eq!(role.bits() - role.otp(), 2 * tree::carry(role.active()));
    }
}

#[test]
fn projection_skips_capacity_and_stops_before_carry_pads() {
    use layout::Role::{Client, Server};
    let mut addresses = (0..Client.active()).map(|bit| Client.address(bit));
    assert!(addresses.by_ref().take(128).eq(0..128));
    let mut remaining = keccak::OUT * 8;
    for block in 0..keccak::BLOCKS {
        let start = 128 + block * 1_600;
        let used = remaining.min(1_088);
        assert!(addresses.by_ref().take(used).eq(start..start + used));
        remaining -= used;
    }
    assert_eq!(remaining, 0);
    assert!(addresses.eq(128 + 1_600 * keccak::BLOCKS..Client.otp()));
    assert!((0..Server.active())
        .map(|bit| Server.address(bit))
        .eq(0..Server.otp()));
}

#[test]
fn unrelated_prewarm_cannot_change_the_client_projection() {
    // Use a public zero statement to isolate the coefficient computation.
    // Changing the local cache must leave all public weights unchanged.
    let statement = vec![0; lattice::STMT_LEN];
    let project = || lattice::project(&statement, [2, 3], [5, 7]).unwrap();
    let expected = project();
    lattice::prewarm(&[0x5a; 96]);
    assert!(project() == expected);
}
