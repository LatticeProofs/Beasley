//! Witness layout and message counts for the two single-opening proofs.
//! The public projection gives positions directly in the committed bit array.
//! Carry masks follow these bits; sumcheck pads are independent GF(2^128) cells.
use super::{keccak, params};

pub(super) const INPUT_BITS: usize = 128;
pub(super) const STATE_BITS: usize = 1600;
pub(super) const ALL_STATE_BITS: usize = keccak::BLOCKS * STATE_BITS;
pub(super) const BLOCK_AXES: usize = keccak::BLOCKS.next_power_of_two().ilog2() as usize;
pub(super) const CHI_ROUNDS: usize = BLOCK_AXES + 11;
pub(super) const TREE_AXES: usize = params::T.next_power_of_two().ilog2() as usize;
pub(super) const TREE_COUNT: usize = 1 << TREE_AXES;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum Role {
    Client = 0,
    Server = 1,
}

impl Role {
    pub(super) const fn otp(self) -> usize {
        match self {
            Self::Client => INPUT_BITS + ALL_STATE_BITS + params::SUFFIX,
            Self::Server => params::SERVER_BITS,
        }
    }

    // All trees have their own one-time masks, including trees on the second
    // limb. A full D-bit carry fits the largest active set in the batch.
    pub(super) const fn bits(self) -> usize {
        self.otp() + params::T * self.depth()
    }

    pub(super) const fn depth(self) -> usize {
        match self {
            Self::Client => {
                if params::RNS {
                    19
                } else {
                    18
                }
            }
            Self::Server => {
                if params::M == 11 {
                    18
                } else {
                    17
                }
            }
        }
    }

    pub(super) const fn keccak_layers(self) -> usize {
        match self {
            Self::Client => keccak::RC.len(),
            Self::Server => 0,
        }
    }

    pub(super) const fn paired_layers(self) -> usize {
        if cfg!(feature = "joint-gkr") && matches!(self, Self::Client) {
            self.depth()
        } else {
            0
        }
    }

    pub(super) const fn terminal_checks(self) -> usize {
        self.keccak_layers() + self.depth() - self.paired_layers()
    }

    /// Axis count v_j = ceil(log2 T) + j for zero-based tree layer j.
    pub(super) const fn axes(layer: usize) -> usize {
        TREE_AXES + layer - 1
    }

    /// The initial tree selectors are fresh. Later layers use the previous
    /// joint point, so only the new child selector cannot share its weight.
    pub(super) const fn shared_prefix(axes: usize) -> usize {
        if !cfg!(feature = "aligned") || axes == TREE_AXES {
            0
        } else if axes > BLOCK_AXES {
            BLOCK_AXES
        } else {
            axes - 1
        }
    }

    /// Paired rounds without a common factor send a third coefficient.
    /// At m=9 the last layer has one extra tree-only round after Keccak.
    pub(super) const fn paired_extra(layer: usize) -> usize {
        let axes = Self::axes(layer);
        axes - Self::shared_prefix(axes) + axes.saturating_sub(CHI_ROUNDS)
    }

    const fn coefficient_count(self) -> usize {
        let mut count = 2 * self.keccak_layers() * CHI_ROUNDS;
        let mut j = 1;
        while j <= self.depth() {
            count += if j <= self.paired_layers() {
                Self::paired_extra(j)
            } else {
                2 * Self::axes(j)
            };
            j += 1;
        }
        count
    }

    pub(super) const fn pads(self) -> usize {
        let initial = matches!(self, Self::Client) as usize;
        initial + self.coefficient_count() + 5 * self.keccak_layers() + 4 * self.depth()
    }

    pub(super) const fn messages(self) -> usize {
        // Each terminal keeps its product pad private. All masked carries
        // fit in one element even with six 19-bit coordinates.
        let initial = matches!(self, Self::Client) as usize;
        initial + self.coefficient_count() + 4 * self.keccak_layers() + 3 * self.depth() + 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dimensions_match_table_two() {
        // The Longfellow layout adds 131 binary packing cells.
        let cells = |role: Role| role.bits().div_ceil(128) + role.pads() + 131;
        let (client, server) = match (params::M, cfg!(feature = "aligned")) {
            (5, true) => (3356, 1050),
            (5, false) => (3635, 1050),
            (6, true) => (3776, 1138),
            (9, true) => (7644, 1446),
            (9, false) => (8012, 1446),
            (11, true) => (9066, 1650),
            (11, false) => (9446, 1650),
            _ => return,
        };
        assert_eq!(cells(Role::Client), client);
        assert_eq!(cells(Role::Server), server);
    }
}
