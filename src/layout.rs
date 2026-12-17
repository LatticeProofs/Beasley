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
pub(super) const CHI_ROUNDS: usize = 8 + 11; // block variables, then wires
const SHAKE_BITS: usize = keccak::OUT * 8;
const SERVER_DEPTH: usize = 17;
const SERVER_ACTIVE: usize = lattice::server::WITNESS;
const SERVER_CARRY_BITS: usize = 18;

// These discriminants are included in the Fiat-Shamir transcript.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(super) enum Role {
    Client = 0,
    Server = 1,
}

impl Role {
    /// First committed bit reserved for a one-time carry pad.
    pub(super) const fn otp(self) -> usize {
        match self {
            Self::Client => INPUT_BITS + ALL_STATE_BITS + lattice::SUFFIX,
            Self::Server => SERVER_ACTIVE,
        }
    }

    pub(super) const fn active(self) -> usize {
        match self {
            Self::Client => tree::L,
            Self::Server => SERVER_ACTIVE,
        }
    }

    pub(super) const fn bits(self) -> usize {
        let carry_width = match self {
            Self::Client => tree::H,
            Self::Server => SERVER_CARRY_BITS,
        };
        self.otp() + 2 * carry_width
    }

    pub(super) const fn depth(self) -> usize {
        match self {
            Self::Client => tree::H,
            Self::Server => SERVER_DEPTH,
        }
    }

    pub(super) const fn keccak_layers(self) -> usize {
        match self {
            Self::Client => keccak::RC.len(),
            Self::Server => 0,
        }
    }

    /// Each layer with n variables needs two masked coefficients per round.
    /// The product trees grow from one variable to the full tree depth.
    const fn coefficient_count(self) -> usize {
        let tree_rounds = self.depth() * (self.depth() + 1) / 2;
        2 * (self.keccak_layers() * CHI_ROUNDS + tree_rounds)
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
        if self == Self::Server || bit < INPUT_BITS {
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
