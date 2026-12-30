//! Error and secret sampling for Table 3. Width s denotes mass proportional
//! to exp(-pi*x^2/s^2). These routines are variable-time research code.

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

fn fresh(n: usize) -> Vec<u8> {
    let mut buf = vec![0; n];
    getrandom::fill(&mut buf).expect("OS random source unavailable");
    buf
}

/// Each of the three classes has exactly 85 preimages among 0..255.
pub fn ternary(n: usize) -> Vec<i64> {
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let missing = n - out.len();
        let bytes = fresh(missing + missing / 128 + 16);
        out.extend(
            bytes
                .into_iter()
                .filter(|&b| b != 255)
                .take(missing)
                .map(|b| (b % 3) as i64 - 1),
        );
    }
    out
}

// Threshold i is round(2^64 * Pr[X <= i - 64]), with X of width 17.5
// conditioned on |X| <= 127. At this precision all other thresholds round
// to zero or 2^64. To regenerate, sum exp(-4*pi*j^2/1225) for j = -127..127,
// normalize the prefix sums by the total and round once (90 decimal digits).
#[rustfmt::skip]
const CDT: [u64; 128] = [
    0x0000000000000001, 0x0000000000000003, 0x000000000000000b, 0x0000000000000027,
    0x0000000000000087, 0x00000000000001ce, 0x000000000000060d, 0x00000000000013da,
    0x0000000000003fda, 0x000000000000c93d, 0x0000000000026d87, 0x000000000007592c,
    0x000000000015cbbe, 0x00000000003f5af7, 0x0000000000b479ff, 0x0000000001f7d714,
    0x0000000005627e96, 0x000000000e704564, 0x0000000025f17fc5, 0x0000000061b9b7b7,
    0x00000000f6b00141, 0x00000002625379fd, 0x00000005c7febc47, 0x0000000dbda30193,
    0x0000002002e55d96, 0x00000049192dcda2, 0x000000a39e7cd5e1, 0x00000166ffe0dcda,
    0x000003042552f41a, 0x0000065c0861273e, 0x00000d251bc1b8b1, 0x00001aa3046e15ab,
    0x000034eb1f7358da, 0x000067131b827434, 0x0000c4d9732de8e3, 0x0001709d8ea1b0ce,
    0x0002a4d9118cac83, 0x0004c2bc4d3c137a, 0x0008680dd7230109, 0x000e8ee8797b6822,
    0x0018ba4e4c85271c, 0x00293298acc7edfc, 0x0043545a6087544c, 0x006bf312c7603c49,
    0x00a9ced89ead30a1, 0x010618bfc2d2052f, 0x018cfd3230458886, 0x024e260867b95fd5,
    0x035d207eee9dc2ab, 0x04d18e323ec9cb36, 0x06c70559e958c245, 0x095c84fa395b1f20,
    0x0cb366f5d13e6d99, 0x10edc490e777e0c4, 0x162c51f9116fbd81, 0x1c8bc97dbd213845,
    0x242214de94b0bffc, 0x2cfb76f481746100, 0x37180607c8330e8b, 0x4269cbad61547bcd,
    0x4ed3d773cf1d45ff, 0x5c2a7d4e4ab21c59, 0x6a34d93816547127, 0x78af8af8af8af8b0,
    0x8750750750750750, 0x95cb26c7e9ab8ed9, 0xa3d582b1b54de3a7, 0xb12c288c30e2ba01,
    0xbd9634529eab8433, 0xc8e7f9f837ccf175, 0xd304890b7e8b9f00, 0xdbddeb216b4f4004,
    0xe374368242dec7bb, 0xe9d3ae06ee90427f, 0xef123b6f18881f3c, 0xf34c990a2ec19267,
    0xf6a37b05c6a4e0e0, 0xf938faa616a73dbb, 0xfb2e71cdc13634ca, 0xfca2df8111623d55,
    0xfdb1d9f79846a02b, 0xfe7302cdcfba777a, 0xfef9e7403d2dfad1, 0xff5631276152cf5f,
    0xff940ced389fc3b7, 0xffbcaba59f78abb4, 0xffd6cd6753381204, 0xffe745b1b37ad8e4,
    0xfff17117868497de, 0xfff797f228dcfef7, 0xfffb3d43b2c3ec86, 0xfffd5b26ee73537d,
    0xfffe8f62715e4f32, 0xffff3b268cd2171d, 0xffff98ece47d8bcc, 0xffffcb14e08ca726,
    0xffffe55cfb91ea55, 0xfffff2dae43e474f, 0xfffff9a3f79ed8c2, 0xfffffcfbdaad0be6,
    0xfffffe99001f2326, 0xffffff5c61832a1f, 0xffffffb6e6d2325e, 0xffffffdffd1aa26a,
    0xfffffff2425cfe6d, 0xfffffffa380143b9, 0xfffffffd9dac8603, 0xffffffff094ffebf,
    0xffffffff9e464849, 0xffffffffda0e803b, 0xfffffffff18fba9c, 0xfffffffffa9d816a,
    0xfffffffffe0828ec, 0xffffffffff4b8601, 0xffffffffffc0a509, 0xffffffffffea3442,
    0xfffffffffff8a6d4, 0xfffffffffffd9279, 0xffffffffffff36c3, 0xffffffffffffc026,
    0xffffffffffffec26, 0xfffffffffffff9f3, 0xfffffffffffffe32, 0xffffffffffffff79,
    0xffffffffffffffd9, 0xfffffffffffffff5, 0xfffffffffffffffd, 0xffffffffffffffff,
];

fn cdt(x: u64) -> i64 {
    CDT.partition_point(|&cutoff| cutoff <= x) as i64 - 64
}

/// Sample the narrow vector e_s with the 64-bit cumulative table.
pub fn small(n: usize) -> Vec<i64> {
    fresh(n.checked_mul(8).unwrap())
        .chunks_exact(8)
        .map(|b| cdt(u64::from_le_bytes(b.try_into().unwrap())))
        .collect()
}

// Consume SHAKE256 output as a stream of little-endian random bits.
struct Stream<R> {
    xof: R,
    word: u128,
    available: u32,
}

impl<R: XofReader> Stream<R> {
    fn bits(&mut self, count: u32) -> u64 {
        debug_assert!(count <= 64);
        if self.available < count {
            let mut next = [0u8; 8];
            self.xof.read(&mut next);
            self.word |= (u64::from_le_bytes(next) as u128) << self.available;
            self.available += 64;
        }
        let result = self.word & ((1u128 << count) - 1);
        self.word >>= count;
        self.available -= count;
        result as u64
    }

    fn below(&mut self, limit: u64) -> u64 {
        let width = u64::BITS - (limit - 1).leading_zeros();
        loop {
            let x = self.bits(width);
            if x < limit {
                return x;
            }
        }
    }

    // Exact Bernoulli(numerator / 2^shift). Compare one byte at a time
    // starting with the most significant byte, consuming extra bits on ties.
    fn dyadic(&mut self, numerator: u128, mut shift: u32) -> bool {
        if numerator == 1u128 << shift {
            return true;
        }
        while shift > 0 {
            let len = shift.min(8);
            shift -= len;
            let r = self.bits(len);
            let bound = ((numerator >> shift) & ((1 << len) - 1)) as u64;
            if r != bound {
                return r < bound;
            }
        }
        false
    }

    // An exact Bernoulli(pi - 3) coin via the Bailey-Borwein-Plouffe series.
    // For k >= 1, a=8k+1, its kth bracket is
    // 4/a-2/(a+3)-1/(a+4)-1/(a+5) = sum_{d=3,4,5} w_d/[a(a+d)]
    // with w=(6,4,5). The k=0 bracket minus 3 equals 2/15.
    // Choosing k with probability (15/16)16^(-k) gives the series weights.
    fn pi_residual(&mut self) -> bool {
        let mut a = 1u64;
        while self.bits(4) == 0 {
            a = a.checked_add(8).expect("BBP index overflow");
        }
        if a == 1 {
            return self.below(225) < 32;
        }
        let d = match self.below(15) {
            0..=5 => 3,
            6..=9 => 4,
            _ => 5,
        };
        self.below(a) < 4 && self.below(a + d) < 4
    }

    // For 0 <= p <= 1, continue step k with probability p/k. The chance
    // of an even number of successes is 1-p+p^2/2!-... = exp(-p).
    // Here p = numerator / 2^shift, optionally multiplied by (pi - 3).
    fn exp_unit(&mut self, numerator: u128, shift: u32, residual: bool) -> bool {
        let mut k = 1u64;
        while self.below(k) == 0
            && self.dyadic(numerator, shift)
            && (!residual || self.pi_residual())
        {
            k = k.checked_add(1).expect("exponential series index overflow");
        }
        k & 1 == 1
    }

    fn exp_coin(&mut self, numerator: u128, shift: u32, residual: bool) -> bool {
        for _ in 0..(numerator >> shift) {
            if !self.exp_unit(1, 0, residual) {
                return false;
            }
        }
        let fraction = numerator & ((1u128 << shift) - 1);
        fraction == 0 || self.exp_unit(fraction, shift, residual)
    }

    fn draw_wide(&mut self, log_s: u32) -> i64 {
        let t_bits = log_s - 1;
        let s = 1u128 << log_s;
        'proposal: loop {
            // For t = s/2, sample U in [0,t) with mass exp(-U/t), then
            // K with mass exp(-K). Thus Y=K*t+U has mass exp(-2Y/s).
            let u = loop {
                let u = self.bits(t_bits);
                if self.exp_unit(u as u128, t_bits, false) {
                    break u;
                }
            };
            let mut k = 0u64;
            while self.exp_unit(1, 0, false) {
                k += 1;
                if k == 16 {
                    continue 'proposal; // |X| must be at most 8s - 1.
                }
            }
            let magnitude = (k << t_bits) + u;
            let negative = self.bits(1) != 0;
            if negative && magnitude == 0 {
                continue; // The Laplace proposal counts zero once.
            }

            // Accept with exp(-pi*z^2 + 2*z - 1/2), z=Y/s. The rational
            // polynomial 3*z^2-2*z+1/2 is positive. The remaining factor
            // exp(-(pi-3)*z^2) is sampled separately without rounding pi.
            let y = magnitude as u128;
            let rational = 3 * y * y + s * s / 2 - 2 * s * y;
            if self.exp_coin(rational, 2 * log_s, false) && self.exp_coin(y * y, 2 * log_s, true) {
                return if negative {
                    -(magnitude as i64)
                } else {
                    magnitude as i64
                };
            }
        }
    }
}

/// Generate RO_E noise from the caller's domain-separated seed and input.
pub fn deterministic_wide(n: usize, log_s: u32, seed: &[u8]) -> Vec<i64> {
    assert!(matches!(log_s, 20 | 36));
    let mut h = Shake256::default();
    h.update(seed);
    let mut stream = Stream {
        xof: h.finalize_xof(),
        word: 0,
        available: 0,
    };
    (0..n).map(|_| stream.draw_wide(log_s)).collect()
}

/// Fresh e'_s, independent of the deterministic coins used by Eval.
pub fn wide(n: usize, log_s: u32) -> Vec<i64> {
    let mut domain = b"Beasley/v1/fresh-wide/".to_vec();
    domain.extend_from_slice(&fresh(32));
    deterministic_wide(n, log_s, &domain)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn narrow_table_boundaries_and_symmetry() {
        assert_eq!(cdt(0), -64);
        assert_eq!(cdt(u64::MAX), 64);
        for (i, &v) in CDT.iter().enumerate() {
            assert_eq!(cdt(v - 1), i as i64 - 64);
            assert_eq!(cdt(v), i as i64 - 63);
            assert_eq!(v as u128 + CDT[127 - i] as u128, 1u128 << 64);
        }
    }

    #[test]
    fn fresh_samples_have_the_requested_support() {
        assert!(ternary(2048).into_iter().all(|x| x.abs() <= 1));
        assert!(small(1024).into_iter().all(|x| x.abs() <= 127));
        for width in [20, 36] {
            let xs = wide(512, width);
            assert_eq!(xs.len(), 512);
            assert!(xs.iter().all(|x| x.abs() < 1 << (width + 3)));
        }
    }

    #[test]
    fn wide_known_answers() {
        // Independent Python hashlib.shake_256 bitstream implementation.
        let vectors: [(u32, [i64; 8], [i64; 8]); 2] = [
            (
                20,
                [
                    -253862, -275419, -354386, -37161, 255, 195419, 565633, 192315,
                ],
                [
                    1077395, 355329, 280974, -1154474, -12866, 150086, -584660, 136107,
                ],
            ),
            (
                36,
                [
                    -3480173359,
                    -6083986598,
                    -42517810539,
                    -18779359243,
                    -41285594779,
                    -19193263609,
                    19344606640,
                    31618114741,
                ],
                [
                    2876480839,
                    51514340336,
                    54784732272,
                    2750476049,
                    5115651477,
                    -28908338848,
                    26720798541,
                    34632400695,
                ],
            ),
        ];
        for (width, first, last) in vectors {
            let xs = deterministic_wide(512, width, b"Beasley/sample-test/v1");
            assert_eq!(xs[..8], first);
            assert_eq!(xs[504..], last);
        }
    }
}
