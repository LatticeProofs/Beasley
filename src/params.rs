//! Fixed profiles from Tables 2 and 3. No dimensions are read from packets.
use super::{PolygeroConfig, Role};
pub const N: usize = 512;
const _: () = assert!(
    (cfg!(feature = "m5") as usize
        + cfg!(feature = "m6") as usize
        + cfg!(feature = "m9") as usize
        + cfg!(feature = "m11") as usize)
        == 1,
    "select exactly one rank"
);
pub const M: usize = if cfg!(feature = "m11") {
    11
} else if cfg!(feature = "m9") {
    9
} else if cfg!(feature = "m6") {
    6
} else {
    5
};
pub const RNS: bool = M > 6;
pub const LIMBS: usize = if RNS { 2 } else { 1 };
pub const DEG: usize = if RNS { 3 } else { 2 };
pub const T: usize = LIMBS * DEG;
pub const QS: [u64; LIMBS] = {
    let mut qs = [0; LIMBS];
    qs[0] = if RNS {
        (1 << 57) - (5 << 12) + 1
    } else {
        0xffff_ffff_0000_0001
    };
    if RNS {
        qs[LIMBS - 1] = (1 << 57) - (13 << 13) + 1;
    }
    qs
};
pub const B: usize = if RNS { 57 } else { 64 };
pub const EXTRA_WORDS: usize = if RNS { 8 } else { 7 };
pub const LIMB_BITS: usize = (M * N + EXTRA_WORDS) * B;
pub const OUT_BITS: usize = LIMBS * LIMB_BITS;
pub const BLOCKS: usize = OUT_BITS.div_ceil(1088);
pub const NC: usize = match M {
    5 | 9 => 2,
    6 | 11 => 3,
    _ => unreachable!(),
};
pub const WC: usize = match M {
    5 | 9 => 5,
    6 | 11 => 6,
    _ => unreachable!(),
};
pub const M1: usize = if RNS { 2 } else { 1 };
pub const M2: usize = 1;
pub const K1: usize = NC + M1 + WC;
pub const K2: usize = NC + M2 + WC;
pub const SUFFIX: usize = (4 * M + 2 * K1) * N;
pub const LOG_S1: u32 = if RNS { 36 } else { 20 };
pub const WIDE: usize = LOG_S1 as usize + 4;
pub const SERVER_BITS: usize = (2 * M + 2 * K2 + 16 * M + WIDE) * N;
pub const POLY: usize = N * B / 8;
pub const C1: usize = (NC + M1) * POLY;
pub const C2: usize = (NC + M2) * POLY;
pub const PK: usize = C2 + 32;
pub const REQ: usize = C1 + M * POLY * LIMBS;
pub const RESP: usize = (2 * M + 1) * POLY * LIMBS;
pub const PRESET: &str = if RNS { "Q64-256" } else { "B2-256" };
pub const ALIGNED: bool = cfg!(feature = "aligned");
pub const SCHEDULE: &str = if ALIGNED { "JointAligned" } else { "Separate" };
const _: () = assert!(
    M != 6 || ALIGNED,
    "Table 2 specifies only the aligned rank-six profile"
);
const _: () = assert!(cfg!(feature = "joint-gkr") == ALIGNED);
impl Role {
    pub(super) fn profile(self) -> (usize, PolygeroConfig) {
        let (words, k, s, n) = match (self, M, ALIGNED) {
            (Self::Client, 5, true) => (3332, 260, 15, 9733),
            (Self::Client, 5, false) => (3611, 264, 15, 9880),
            (Self::Server, 5, _) => (1026, 169, 12, 6159),
            (Self::Client, 6, true) => (3752, 286, 17, 10837),
            (Self::Server, 6, _) => (1114, 167, 12, 6086),
            (Self::Client, 9, true) => (7644, 383, 22, 14774),
            (Self::Client, 9, false) => (8012, 384, 22, 14811),
            (Self::Server, 9, _) => (1446, 195, 11, 7044),
            (Self::Client, 11, true) => (9066, 399, 23, 15436),
            (Self::Client, 11, false) => (9446, 400, 23, 15473),
            (Self::Server, 11, _) => (1650, 200, 12, 7302),
            _ => unreachable!(),
        };
        (words, PolygeroConfig { k, s, n, t: 50 })
    }
    pub(super) fn config(self) -> PolygeroConfig {
        self.profile().1
    }
}
