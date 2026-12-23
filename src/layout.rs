//! Logical witness layout for the two proofs.
//!
//! The ring projection sees a contiguous list of active bits. The client
//! commitment also holds the capacity and unused bits of every Keccak state.
//! Only `address` translates between these two index spaces. Carry masks
//! follow the committed bits. Sumcheck pads are separate GF(2^128) cells.

use super::{keccak, lattice, tree};

pub(super) const INPUT_BITS: usize = 16 * 8;
const RATE_BITS: usize = keccak::RATE * 8;
pub(super) const STATE_BITS: usize = 25 * 64;
pub(super) const ALL_STATE_BITS: usize = keccak::BLOCKS * STATE_BITS;
pub(super) const CHI_ROUNDS: usize = keccak::BLOCK_ROUNDS + 11;
const _: () = assert!(tree::H <= CHI_ROUNDS);
const SHAKE_BITS: usize = keccak::OUT * 8;
const SERVER_DEPTH: usize = if cfg!(feature = "binding-rows") {
    16
} else {
    17
};
const SERVER_ACTIVE: usize = lattice::server::WITNESS;
const SERVER_CARRY_BITS: usize = 18;

// These discriminants are included in the Fiat-Shamir transcript.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum Role {
    Client = 0,
    Server = 1,
    #[cfg(feature = "binding-rows")]
    Key = 2,
}

impl Role {
    /// First committed bit reserved for a one-time carry pad.
    pub(super) const fn otp(self) -> usize {
        match self {
            Self::Client => INPUT_BITS + ALL_STATE_BITS + lattice::SUFFIX,
            Self::Server => SERVER_ACTIVE,
            #[cfg(feature = "binding-rows")]
            Self::Key => lattice::server::KEY_WITNESS,
        }
    }

    pub(super) const fn active(self) -> usize {
        match self {
            Self::Client => tree::L,
            Self::Server => SERVER_ACTIVE,
            #[cfg(feature = "binding-rows")]
            Self::Key => lattice::server::KEY_WITNESS,
        }
    }

    pub(super) const fn bits(self) -> usize {
        let carry_width = match self {
            Self::Client => tree::H,
            _ => SERVER_CARRY_BITS,
        };
        self.otp() + 2 * carry_width
    }

    pub(super) const fn depth(self) -> usize {
        match self {
            Self::Client => tree::H,
            _ => SERVER_DEPTH,
        }
    }

    pub(super) const fn keccak_layers(self) -> usize {
        match self {
            Self::Client => keccak::RC.len(),
            _ => 0,
        }
    }

    /// The server always has a standalone tree. In a joint client proof
    /// pair the first H Keccak reductions with tree layers 1 through H.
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

    /// Number of first block rounds with a common equality factor. This
    /// excludes the selector, which is always the last active tree axis.
    pub(super) const fn shared_prefix(depth: usize) -> usize {
        if !cfg!(feature = "aligned") {
            0
        } else if depth > keccak::BLOCK_ROUNDS {
            keccak::BLOCK_ROUNDS
        } else {
            depth - 1
        }
    }

    /// Each ordinary round has two masked messages. A paired active
    /// round needs only one extra message, or none for a shared factor.
    const fn coefficient_count(self) -> usize {
        let mut count = 2 * self.keccak_layers() * CHI_ROUNDS;
        let mut depth = 1;
        while depth <= self.depth() {
            count += if depth <= self.paired_layers() {
                depth - Self::shared_prefix(depth)
            } else {
                2 * depth
            };
            depth += 1;
        }
        count
    }

    pub(super) const fn pads(self) -> usize {
        // The client masks its initial sponge claim. Each terminal has two
        // input pads, a cross-term pad and a product pad, plus one for F at chi.
        let initial = matches!(self, Self::Client) as usize;
        initial + self.coefficient_count() + 5 * self.keccak_layers() + 4 * self.depth()
    }

    pub(super) const fn messages(self) -> usize {
        // The product pad itself stays committed. Both roles send one word
        // containing both masked carries. Only the client sends a sponge claim.
        let initial = matches!(self, Self::Client) as usize;
        initial + self.coefficient_count() + 4 * self.keccak_layers() + 3 * self.depth() + 1
    }

    /// Map an active bit to its committed position, skipping sponge capacity.
    pub(super) fn address(self, bit: usize) -> usize {
        if self != Self::Client || bit < INPUT_BITS {
            return bit;
        }
        let offset = bit - INPUT_BITS;
        if offset < SHAKE_BITS {
            let block = offset / RATE_BITS;
            let within_rate = offset % RATE_BITS;
            INPUT_BITS + block * STATE_BITS + within_rate
        } else {
            INPUT_BITS + ALL_STATE_BITS + (offset - SHAKE_BITS)
        }
    }
}
