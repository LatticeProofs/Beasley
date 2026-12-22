//! Experimental H_A(x) = A s_x + e_x over the existing negacyclic ring.
//! The authenticated setup supplies the first seed. The matrix tag separates
//! A from ck1. No secret seed or additional opening is transmitted.
use super::{add, adjoint, matrix, minus, sub, times, Ntt, E, H, HASH_A, N};

const WORDS: usize = 5 * N;
const _: () = assert!(H == 2 * WORDS * 4);

// Four stream bits per coefficient. Low nibble first, then high nibble.
fn cbd2(bits: u8) -> u64 {
    sub(
        (bits & 3).count_ones() as u64,
        (bits & 12).count_ones() as u64,
    )
}

pub(super) fn hash_words(shake: &[u8], seed: &[u8]) -> Vec<u64> {
    assert_eq!(shake.len(), H / 8);
    assert_eq!(seed.len(), 32);
    let (s, e) = shake.split_at(WORDS / 2);
    let decode = |&v: &u8| [cbd2(v), cbd2(v >> 4)];
    let mut out = Ntt::new().apply(
        matrix(HASH_A, seed, 5, 5).to_vec(),
        s.iter().flat_map(decode).collect(),
    );
    for (a, noise) in out.iter_mut().zip(e.iter().flat_map(decode)) {
        *a = add(*a, noise);
    }
    out
}

// Compose the ring projection with CBD2. The first half uses the same
// quotient-free adjoint as V_r. The second half has the identity matrix.
pub(super) fn project_bits(
    seed: &[u8],
    weights: &[E],
    powers: &[E],
    alpha: E,
    modulus: E,
    dest: &mut [E],
) {
    let (s, e) = dest.split_at_mut(4 * WORDS);
    let mut kernel = vec![[0, 0]; 2 * WORDS];
    adjoint(
        &matrix(HASH_A, seed, 5, 5),
        weights,
        alpha,
        modulus,
        &mut kernel,
    );
    let (pos, neg) = kernel.split_at(WORDS);
    for ((bits, &p), &n) in s.chunks_exact_mut(4).zip(pos).zip(neg) {
        bits.copy_from_slice(&[p, p, n, n]);
    }
    for (poly, &weight) in e.chunks_exact_mut(4 * N).zip(weights) {
        for (bits, &power) in poly.chunks_exact_mut(4).zip(powers) {
            let p = times(weight, power);
            let n = minus([0, 0], p);
            bits.copy_from_slice(&[p, p, n, n]);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::Q;
    use super::*;
    use sha2::{Digest, Sha256};

    #[test]
    fn hash_prg_reference() {
        // Python hashlib SHAKE256, LSB-first bits, schoolbook multiplication
        // followed by X^512 = -1. Check all 2560 coefficients in LE order.
        let x: [u8; 16] = std::array::from_fn(|i| i as u8);
        let mut seed: [u8; 32] = std::array::from_fn(|i| i as u8);
        let shake = crate::xof(&x, H / 8);
        let h = hash_words(&shake, &seed);
        assert_eq!(h.len(), WORDS);
        let mut digest = Sha256::new();
        for &v in &h {
            assert!(v < Q);
            digest.update(v.to_le_bytes());
        }
        let expected: [u8; 32] = [
            71, 180, 121, 110, 152, 83, 51, 144, 153, 202, 36, 220, 112, 187, 159, 99, 28, 111, 86,
            194, 205, 197, 37, 147, 202, 249, 247, 193, 141, 223, 122, 118,
        ];
        assert_eq!(&digest.finalize()[..], &expected);
        seed[31] ^= 1;
        assert_ne!(h, hash_words(&shake, &seed));
    }

    #[test]
    fn direct_error_and_zero_input() {
        let mut shake = vec![0; H / 8];
        assert_eq!(hash_words(&shake, &[1; 32]), vec![0; WORDS]);
        shake[WORDS / 2] = 0xc3;
        shake[WORDS - 1] = 0x41;
        let h = hash_words(&shake, &[1; 32]);
        assert_eq!(&h[..2], &[2, Q - 2]);
        assert_eq!(&h[WORDS - 2..], &[1, Q - 1]);
        assert!(h[2..WORDS - 2].iter().all(|&v| v == 0));
    }
}
