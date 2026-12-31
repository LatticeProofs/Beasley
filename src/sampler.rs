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

// Left half of the 256-bit cumulative distribution table for D_{Z, 17.5}
// conditioned on |X| <= 127. Threshold i in 0..127 is
// round(2^256 * Pr[X <= i - 127 | |X| <= 127]) < 2^255, split into its top
// 64-bit word (zero for i < 64, strictly increasing in CDT_HI for i >= 64)
// and its lower three big-endian 64-bit words in CDT_LO[i]. To regenerate,
// sum exp(-4*pi*j^2/1225) for j = -127..=127 at >=120 decimal digits,
// normalize the prefix sums for j = -127..=-1 by the total, and round once.
const CDT_ZERO_HI: usize = 64;

#[rustfmt::skip]
const CDT_HI: [u64; 127 - CDT_ZERO_HI] = [
    0x0000000000000002, 0x000000000000000a, 0x0000000000000026, 0x0000000000000087,
    0x00000000000001ce, 0x000000000000060c, 0x00000000000013da, 0x0000000000003fd9,
    0x000000000000c93c, 0x0000000000026d87, 0x000000000007592c, 0x000000000015cbbe,
    0x00000000003f5af6, 0x0000000000b479fe, 0x0000000001f7d713, 0x0000000005627e96,
    0x000000000e704564, 0x0000000025f17fc5, 0x0000000061b9b7b7, 0x00000000f6b00140,
    0x00000002625379fc, 0x00000005c7febc47, 0x0000000dbda30192, 0x0000002002e55d95,
    0x00000049192dcda1, 0x000000a39e7cd5e1, 0x00000166ffe0dcd9, 0x000003042552f41a,
    0x0000065c0861273e, 0x00000d251bc1b8b1, 0x00001aa3046e15ab, 0x000034eb1f7358d9,
    0x000067131b827434, 0x0000c4d9732de8e2, 0x0001709d8ea1b0cd, 0x0002a4d9118cac83,
    0x0004c2bc4d3c137a, 0x0008680dd7230108, 0x000e8ee8797b6822, 0x0018ba4e4c85271b,
    0x00293298acc7edfb, 0x0043545a6087544b, 0x006bf312c7603c48, 0x00a9ced89ead30a1,
    0x010618bfc2d2052e, 0x018cfd3230458885, 0x024e260867b95fd5, 0x035d207eee9dc2aa,
    0x04d18e323ec9cb35, 0x06c70559e958c244, 0x095c84fa395b1f1f, 0x0cb366f5d13e6d99,
    0x10edc490e777e0c3, 0x162c51f9116fbd81, 0x1c8bc97dbd213844, 0x242214de94b0bffb,
    0x2cfb76f481746100, 0x37180607c8330e8b, 0x4269cbad61547bcc, 0x4ed3d773cf1d45ff,
    0x5c2a7d4e4ab21c59, 0x6a34d93816547127, 0x78af8af8af8af8af,
];

#[rustfmt::skip]
const CDT_LO: [[u64; 3]; 127] = [
    [0x0000000000000000, 0x0000000000000000, 0x00000000000023f9],
    [0x0000000000000000, 0x0000000000000000, 0x0000000000020611],
    [0x0000000000000000, 0x0000000000000000, 0x00000000001abf77],
    [0x0000000000000000, 0x0000000000000000, 0x000000000158c29f],
    [0x0000000000000000, 0x0000000000000000, 0x0000000011001773],
    [0x0000000000000000, 0x0000000000000000, 0x00000000d23fbc28],
    [0x0000000000000000, 0x0000000000000000, 0x00000009f382978d],
    [0x0000000000000000, 0x0000000000000000, 0x0000007621a6b1c9],
    [0x0000000000000000, 0x0000000000000000, 0x0000055dece57a52],
    [0x0000000000000000, 0x0000000000000000, 0x00003d27952ef576],
    [0x0000000000000000, 0x0000000000000000, 0x0002aab8ff0ee5e5],
    [0x0000000000000000, 0x0000000000000000, 0x001d2b63799ae9b8],
    [0x0000000000000000, 0x0000000000000000, 0x013894d65bdc6516],
    [0x0000000000000000, 0x0000000000000000, 0x0cd1c4940106a5b6],
    [0x0000000000000000, 0x0000000000000000, 0x83dcf92cd6539766],
    [0x0000000000000000, 0x0000000000000005, 0x30e512e5698db19e],
    [0x0000000000000000, 0x0000000000000033, 0x41150b2c9a6270eb],
    [0x0000000000000000, 0x00000000000001ef, 0xd11c4f4c27c1d22c],
    [0x0000000000000000, 0x000000000000125b, 0x38d297d99b6cfb6b],
    [0x0000000000000000, 0x000000000000aa73, 0xf0db073ffcf28bf1],
    [0x0000000000000000, 0x0000000000060ebb, 0xafa9bef16c88e652],
    [0x0000000000000000, 0x000000000035fe70, 0x7e0ac96dd0e591f4],
    [0x0000000000000000, 0x0000000001d7874a, 0xc2700e84b055c734],
    [0x0000000000000000, 0x000000000fc27a6f, 0x2fde04fbea54b5cf],
    [0x0000000000000000, 0x00000000841cca5e, 0x9d73e83bb958c516],
    [0x0000000000000000, 0x000000043d11f266, 0xf0283729cff74a6f],
    [0x0000000000000000, 0x000000221b86c02c, 0x7fc2d7a667963e2e],
    [0x0000000000000000, 0x0000010ce8202a42, 0x7112e56f3a42e133],
    [0x0000000000000000, 0x0000081d2cc458aa, 0xe19f0063f8abacd9],
    [0x0000000000000000, 0x00003d687484a7f3, 0x362d4e3169e361a8],
    [0x0000000000000000, 0x0001c757d24eb61a, 0x50fa4bfe44695b2c],
    [0x0000000000000000, 0x000cec11d0f4d0f3, 0xcdeca3d98d3c51d9],
    [0x0000000000000000, 0x005bfae72f62e592, 0xc38b2f92e3aebeb6],
    [0x0000000000000000, 0x0281789d72f24929, 0x8c9398d5ec1d0712],
    [0x0000000000000000, 0x111f2444140de499, 0x83d49dc87e66f87d],
    [0x0000000000000000, 0x72a00a9c2a0a05fa, 0x636f7e72abfd32e8],
    [0x0000000000000002, 0xefde211b505cee2d, 0xdad1c1216de7dd44],
    [0x0000000000000012, 0xe00b7d367913501e, 0x29f2709e7b2c3add],
    [0x0000000000000076, 0xda55a129d78f050f, 0x10ca8b4bd0eec88b],
    [0x00000000000002dd, 0x42d141434567e3c1, 0xa61fe42370a01548],
    [0x0000000000001150, 0x6644459f372da41c, 0x1c01e34e0a9bef0c],
    [0x000000000000668b, 0x5b859e1fe7744b61, 0xe3347c234b6676d6],
    [0x000000000002530e, 0x8de9144054fd9a7d, 0x8497a858bb5132c0],
    [0x00000000000d374c, 0x22655877e7cbc6fb, 0xab3ef4c4511414a6],
    [0x0000000000499fb2, 0x03be2dcf2dd4800d, 0xadb37f08545d545b],
    [0x000000000191dbff, 0x21b9931c9e297a65, 0x9f45565a71a82f9d],
    [0x000000000865294e, 0x5f311a3be7e30dd4, 0xe83e46f12856c634],
    [0x000000002bfdb71d, 0x33ac6f83e3714c4a, 0x448a04bf50090d55],
    [0x00000000e1dc8b13, 0x7f740b218714ad99, 0x385b6efad5641302],
    [0x0000000470390963, 0x42512924ef71d0be, 0xbad3bcf728c916c5],
    [0x00000015e08ae2b0, 0x2e230f1747b255e1, 0xac9cd55a5df97e46],
    [0x00000069a88812f8, 0x713083f900035118, 0x1e73886419a6bd76],
    [0x000001f3fed74719, 0x9039d2e5edd29e78, 0x76982d2570a18967],
    [0x0000090e5996b702, 0xa49c96b5b4db5ce6, 0x2bfa94c82f56bc39],
    [0x00002924d03b65d5, 0x5cf93e3e1c7c2c34, 0x0537360ab43be8e7],
    [0x0000b72845df71cf, 0x6f5c918eeba7c413, 0xc0bf0f19c1360326],
    [0x00031eea42c25af8, 0x9e3c7863cf0845fb, 0x9e7a4aab8b5bbcb4],
    [0x000d569116c0c53d, 0x7f9c6f034f7b2f44, 0x6f1534f78b248f61],
    [0x0037dbd96bc5ea9b, 0x928d05af162fff38, 0x51421014aeb25da0],
    [0x00e5380d941729c8, 0x66f49c2f63749e3e, 0xef93c18151b871d1],
    [0x0399ab5defced77b, 0x0356d5a5d6abdf3c, 0x336191c4c98a74dc],
    [0x0e2f5935fa624e53, 0xd7f0c8d1c48c8d3f, 0x9cd4cf6b30b4344b],
    [0x36c376fdf655f220, 0xcd2b9515be8ffec5, 0x3b9575cefaa0ac82],
    [0xcf2bb7487a8acbe4, 0x01f2441b764de2d2, 0x36f4f26911a6c8da],
    [0xfff7390f2cfdc355, 0x572f9c229255d3cf, 0x1ac03ed91b521b88],
    [0xe58d73f979136935, 0x9cf5e122917075b7, 0x1a978a9ee730690a],
    [0xc918ce90052cd4ad, 0x871569d111cee6b9, 0xb26e09949318f059],
    [0x4773f65c241151be, 0xa05bb25e7450b86d, 0x36015c83ce3cfe2c],
    [0x5c561b0b1d46ebcb, 0x708f7b84f3b357c3, 0x3ea12e2930082c71],
    [0x8b8709848ae414bd, 0x5c3054a533ecb4be, 0x39d2b2f5eafeb6f1],
    [0x55db58793e8f3836, 0xd7eb3b093af286d0, 0x1840e8cea6c4fe45],
    [0xb0fd2fdcf75004b6, 0x6dbf271390b71aaa, 0x03b8a73884f7c03d],
    [0xaf2577cff22b7b64, 0xe1507237131c35f9, 0x9dfaeafdbae35d06],
    [0x78bc89fb0af5f37e, 0x7ed2521e0c4c0396, 0x0251a0ff0ff4ad9a],
    [0x36b19244924ea900, 0x9f547a5de7b9af5f, 0xce03f39dfcb553f5],
    [0x1ec9702108f94d78, 0xbab58ad224d39912, 0x47a2bdc549be1622],
    [0x85071933aec46b38, 0x300a9c6dab6d79d5, 0xda6192271f74ffa3],
    [0xd3370c0891d2f716, 0xf927604708a7e762, 0x0e082eaa963e3b29],
    [0x9c69ea42c56fd027, 0x02825a99cabfdfb2, 0xd4091147ea10ee04],
    [0x7d668edb6277f5c1, 0xd6e91a3b9f6e6583, 0xa193f82f88045651],
    [0x3f7c42d1ab0a6913, 0xe5d55086a5a6e8b7, 0x162fafc8ab9cdfff],
    [0x0c9ae7ea5799406d, 0x1d2e4c3f81683045, 0x11f9c4fc01b87785],
    [0x1fbdd9b920a86927, 0xa0aac8d8122d61fc, 0x7a2739359f2bb3b5],
    [0xb927a0f88394fbb9, 0xabba536899f0de7f, 0x120a6e040759e549],
    [0xd3177820f54c7f23, 0x5385e26134931baa, 0x2d6367d5b3428ff1],
    [0x34bf4da2e92ecdd7, 0x7227a5239433ec88, 0x5806aa379bd88dce],
    [0xafa6ed16047a39ee, 0x1ab0cf6b05771f7f, 0xace5cfdc05946d76],
    [0xaf5afa21c335ceb0, 0x9d31197ce47440c9, 0x059b375e0a446a67],
    [0x88e4bf4e719ce795, 0x9518efd36267904b, 0x196e5d788c0d230e],
    [0x2ca0dbb28c9cb824, 0xf3eee95a47afaea8, 0xf335730ed3d95d87],
    [0xadc93d2ed3af2ccb, 0x1b9859ff624a0516, 0x45126e054acb560f],
    [0x2f0e02127a1d6d34, 0xf1e953feace175d1, 0xa50ccef58b607107],
    [0x7239afce618fc1d5, 0x748a0e8d91526a82, 0xd21e5189fb40537d],
    [0x44e4fc749f864b2b, 0xc0d8aae91bc178ca, 0x4c086cc9686cdea3],
    [0x6ba36ee276e12092, 0xc39349042d14f953, 0x78a22596a9f1d40a],
    [0xc6fa6c0c96697026, 0xa06f7f88fb04f87f, 0xd7258b858f0a2c61],
    [0x230e4c08f29ef745, 0xe349c4b4f3d3e6d1, 0xf2043a91e164261d],
    [0xaea1d6ba7cb51831, 0x27560c93d9494042, 0xa8be57f95ec2300f],
    [0x9cdc8cd32dfe611c, 0xa411a6ea1d21d6ae, 0x6296ae4e4115f816],
    [0x118081f526e925c6, 0xe27a340f60bb07f5, 0xabd54043d2d6d62b],
    [0x048af5d4431d48fe, 0x90ee56aa3733a0ae, 0x6e5db733e8c98350],
    [0x87da20ff22c62b0b, 0x2cc9359b726d8d91, 0x5fe832a64170a36d],
    [0x2ea12cc06b6108da, 0x772c0355f793915a, 0x11c57ff7b74e4fa6],
    [0x845787b9fef1e3a8, 0x5ac1bd669a4024f1, 0xf790ea3f4d4c86d5],
    [0xf72330ff0169bcd2, 0x08a88db42ef344df, 0xf188717094a41850],
    [0x9fe3a226235802c3, 0x34d8c46358dd203a, 0x3fb62838c8c6096b],
    [0xb4a5fbb586ef07d3, 0x0ba6cbd8cd4acdc0, 0x82631ea1df87308c],
    [0x6b0387378a89a353, 0xe4ccd130d37f5c6d, 0x52cf5b2fabefd8ec],
    [0xd4a87435b5c594d2, 0xe68c328e48a65fa1, 0x3197dbf452a774bf],
    [0xfb65b1d5c3c1518a, 0x115b5f5bf71f5a5e, 0xb96322199930292f],
    [0x759df9808956a6ee, 0x2f17c08a7661c0e0, 0x4034ae788f31422c],
    [0x97aa35f79e3d0ff3, 0xd6c43b4a94ea3d85, 0xeff8c86e013a3750],
    [0xbaf545f2483a37bd, 0x7bb43ffb5b3cad74, 0x8f53421773035b7d],
    [0x85acca72456aaaf3, 0x2facc728624ae4f7, 0xa85d59dc3e7adacc],
    [0xa6c85bca63218f01, 0x528b8839eb655539, 0xefaa7575a492b5a1],
    [0x0f37f95d9a79c047, 0xf4bef7552f443357, 0x41bb978a6b57abda],
    [0x8d201c4e0fa43d22, 0xaeb355457dad95c1, 0x0d2bc16127a8f5e2],
    [0x2916b016a7484e55, 0x16e3890ed45ec390, 0x6e31b432e4930dc7],
    [0xfbb4cdec592cb065, 0xfabe4b489eb09945, 0x714a3dd52a66e933],
    [0xa97a492c980acb32, 0xce962b2e28b1dca1, 0x25abf8ef27c4d3e6],
    [0x6dc178b21632dd05, 0x9434d1f51d5e1a42, 0xf176096301b2c40a],
    [0x682f6032110c9b02, 0xa07457b21e62ef1e, 0xa51620f3dc7b133c],
    [0xf2c1526e2bd7088e, 0x15f341f351224183, 0xbf13d1afe4b81737],
    [0x135f8ed524f9541b, 0x4e236db2f2d024ab, 0x9adc33e7f2949450],
    [0x5503668f04499ba2, 0x84c8c94afa2c5243, 0x93d95659e4018c69],
    [0x392b02e566a15aae, 0xe6cca8fd85339a58, 0x88cca89e539177f8],
    [0x8af8af8af8af8af8, 0xaf8af8af8af8af8a, 0xf8af8af8af8af886],
];

// Compare the top 64 bits first; only on the 2^-57 event of a tie with zero
// or one of the 63 nonzero high words do we draw the lower 192 bits.
fn cdt_lazy(u0: u64, draw_lo: impl FnOnce() -> [u64; 3]) -> i64 {
    let positive = (u0 >> 63) != 0;
    let hi = if positive { !u0 } else { u0 };
    let pos = if hi == 0 {
        let lo = draw_lo();
        CDT_LO[..CDT_ZERO_HI].partition_point(|c| *c <= lo)
    } else {
        let idx = CDT_HI.partition_point(|&c| c < hi);
        if idx < CDT_HI.len() && CDT_HI[idx] == hi {
            let lo = draw_lo();
            CDT_ZERO_HI + idx + usize::from(CDT_LO[CDT_ZERO_HI + idx] <= lo)
        } else {
            CDT_ZERO_HI + idx
        }
    };
    let mag = 127 - pos as i64;
    if positive {
        mag
    } else {
        -mag
    }
}

fn fresh_lo() -> [u64; 3] {
    let bytes = fresh(24);
    [
        u64::from_le_bytes(bytes[0..8].try_into().unwrap()),
        u64::from_le_bytes(bytes[8..16].try_into().unwrap()),
        u64::from_le_bytes(bytes[16..24].try_into().unwrap()),
    ]
}

/// Sample the narrow vector e_s using the 256-bit symmetric cumulative
/// distribution table over [-127, 127] with a 64-bit fast path.
pub fn small(n: usize) -> Vec<i64> {
    fresh(n.checked_mul(8).unwrap())
        .chunks_exact(8)
        .map(|b| cdt_lazy(u64::from_le_bytes(b.try_into().unwrap()), fresh_lo))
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

    fn cdt_threshold(i: usize) -> [u64; 4] {
        let hi = if i < CDT_ZERO_HI {
            0
        } else {
            CDT_HI[i - CDT_ZERO_HI]
        };
        let [w2, w1, w0] = CDT_LO[i];
        [hi, w2, w1, w0]
    }

    fn sub1(mut u: [u64; 4]) -> [u64; 4] {
        for w in u.iter_mut().rev() {
            let (next, borrow) = w.overflowing_sub(1);
            *w = next;
            if !borrow {
                break;
            }
        }
        u
    }

    fn cdt_ref(u: [u64; 4]) -> i64 {
        let positive = (u[0] >> 63) != 0;
        let v = if positive { u.map(|w| !w) } else { u };
        let pos = (0..127).take_while(|&i| cdt_threshold(i) <= v).count();
        let mag = 127 - pos as i64;
        if positive {
            mag
        } else {
            -mag
        }
    }

    fn eval_cdt(u: [u64; 4]) -> i64 {
        let positive = (u[0] >> 63) != 0;
        let lo = if positive {
            [!u[1], !u[2], !u[3]]
        } else {
            [u[1], u[2], u[3]]
        };
        cdt_lazy(u[0], || lo)
    }

    #[test]
    fn narrow_table_boundaries_and_symmetry() {
        assert!(CDT_HI[0] > 0);
        assert!(CDT_HI.windows(2).all(|w| w[0] < w[1]));
        assert!(*CDT_HI.last().unwrap() < (1u64 << 63));
        assert!(CDT_LO[0] > [0; 3]);
        assert!(CDT_LO[..CDT_ZERO_HI].windows(2).all(|w| w[0] < w[1]));
        assert_eq!(eval_cdt([0; 4]), -127);
        assert_eq!(eval_cdt([u64::MAX; 4]), 127);
        assert_eq!(eval_cdt([(1u64 << 63) - 1, u64::MAX, u64::MAX, u64::MAX]), 0);
        assert_eq!(eval_cdt([1u64 << 63, 0, 0, 0]), 0);
        // Fast path must not draw lower limbs when top 64 bits do not tie.
        assert_eq!(cdt_lazy(1, || panic!("unexpected fallback")), -63);
        assert_eq!(cdt_lazy(!1u64, || panic!("unexpected fallback")), 63);
        assert_eq!(cdt_lazy(1u64 << 63, || panic!("unexpected fallback")), 0);
        for i in 0..127 {
            let t = cdt_threshold(i);
            let prev = sub1(t);
            let expected_lo = i as i64 - 127;
            let expected_hi = i as i64 - 126;
            assert_eq!(eval_cdt(prev), expected_lo);
            assert_eq!(eval_cdt(t), expected_hi);
            assert_eq!(eval_cdt(prev), cdt_ref(prev));
            assert_eq!(eval_cdt(t), cdt_ref(t));
            // Exact symmetry under bitwise complement U -> (2^256 - 1) - U.
            assert_eq!(eval_cdt(prev.map(|w| !w)), -expected_lo);
            assert_eq!(eval_cdt(t.map(|w| !w)), -expected_hi);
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
