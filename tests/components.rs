//! Run the component tests with the production arithmetic and XOF.
//! The dependency's own test-only proof constructors are never enabled.
use longfellow_zk::{mul, random, xof};

const LAYOUT_DOMAIN: &[u8] = if cfg!(feature = "joint-mask") {
    b"P21/"
} else if cfg!(feature = "packed") {
    b"P20/"
} else {
    b""
};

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

#[cfg(feature = "joint-gkr")]
#[path = "../src/joint.rs"]
mod joint;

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
    let layout = usize::from(cfg!(feature = "packed")) + usize::from(cfg!(feature = "joint-mask"));
    let gkr = usize::from(cfg!(feature = "joint-gkr")) + usize::from(cfg!(feature = "aligned"));
    let (active, bits, pads, messages) = if cfg!(feature = "hash-prg") {
        (
            [72_832, 53_376, 42_112],
            [82_786, 63_328, 52_064],
            if layout == 0 {
                [1311, 1158, 1077]
            } else {
                [1225, 1089, 1024]
            },
            if layout == 0 {
                [1271, 1118, 1037]
            } else {
                [1186, 1050, 985]
            },
        )
    } else if cfg!(feature = "mds") {
        (
            [216_640, 197_184, 185_920],
            [293_988, 274_532, 263_268],
            [1_447, 1_276, 1_168],
            [1_406, 1_235, 1_127],
        )
    } else {
        (
            [298_112, 278_656, 267_392],
            [413_990, 394_534, 383_270],
            [1_489, 1_299, 1_183],
            [1_447, 1_257, 1_141],
        )
    };
    assert_eq!(Client.active(), active[layout]);
    assert_eq!(Client.bits(), bits[layout]);
    assert_eq!(Client.pads(), pads[gkr]);
    assert_eq!(Client.messages(), messages[gkr]);
    let independent = if cfg!(feature = "hash-prg") {
        [41, 40, 40][layout]
    } else if cfg!(feature = "mds") {
        42
    } else {
        43
    };
    assert_eq!(
        Client.terminal_checks(),
        if gkr == 0 { independent } else { 24 }
    );
    assert_eq!(
        Server.terminal_checks(),
        if cfg!(feature = "binding-rows") {
            16
        } else {
            17
        }
    );
    assert_eq!(lattice::STMT_LEN, [147_520, 69_696, 45_136][layout]);
    assert_eq!(
        (Server.active(), Server.pads(), Server.messages()),
        if cfg!(feature = "binding-rows") {
            (62_464, 336, 321)
        } else {
            (72_192, 374, 358)
        }
    );
    #[cfg(feature = "binding-rows")]
    {
        let role = layout::Role::Key;
        assert_eq!(
            (role.active(), role.bits(), role.pads(), role.messages()),
            (36352, 36388, 336, 321)
        );
        assert_eq!(tree::width(role.active()), 1 << 16);
        assert_eq!(role.terminal_checks(), 16);
        assert_eq!(role.bits() - role.otp(), 2 * tree::carry(role.active()));
    }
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

#[cfg(feature = "binding-rows")]
#[test]
fn certificate_cache_is_exact_and_thread_local() {
    use longfellow_zk::qfrs::voprf as v;
    let setup: [u8; 96] = random(96).try_into().unwrap();
    let (pk, sk) = v::keygen(&setup);
    let (cert, _) = v::certify_key(&setup, &pk, &sk).unwrap();
    let evaluate = || v::eval(&setup, &pk, &sk, &[0; 16]);
    assert!(evaluate().is_err());
    assert!(v::validate_key(&setup, &pk, &cert).unwrap().is_some());
    assert!(evaluate().is_ok());
    assert!(v::validate_key(&setup, &pk, &cert).unwrap().is_none());
    let mut modified = cert.clone();
    modified[8] ^= 1;
    assert!(v::validate_key(&setup, &pk, &modified).is_err());
    assert!(v::validate_key(&[0; 96], &pk, &cert).is_err());
    std::thread::scope(|scope| {
        scope.spawn(|| assert!(evaluate().is_err())).join().unwrap();
    });
    let (other_pk, other_sk) = v::keygen(&setup);
    let (other_cert, _) = v::certify_key(&setup, &other_pk, &other_sk).unwrap();
    assert!(v::validate_key(&setup, &other_pk, &other_cert)
        .unwrap()
        .is_some());
    assert!(evaluate().is_err());
}
