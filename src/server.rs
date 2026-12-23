//! R2-A with signed binary witnesses. LeOPaRd Figures 8-10 (2026-12-06),
//! with an empty public tag. The caller verifies NIZK1 and consumes
//! the one-use slot before releasing a response, then verifies NIZK2
//! before finalization. Storage and proof checks live in the wrappers.
//! This research code uses variable-time sampling and does not erase secrets.
//!
//! pk: ck1_seed[32] || ck3_seed[32] || ck2_seed[32] || c_k[15] || c_s[32]
//! sk: seed[16] || packed k+,k-,rho_k+,rho_k- (least significant bit first)
//! With binding-rows, append b_*[3] to pk and the packed 7-bit errors
//! e_*[3] to sk. The separate key proof links b_* to the original c_k.
//! Both modes bind v[10] || u[1] in R2. Split mode sends v in advance.
//! Merged mode sends both components with the proof.

use super::*;

const CK_END: usize = 96 + 15 * N * 8;
const BASE_PK: usize = CK_END + 32;
const STAR_ROWS: usize = if cfg!(feature = "binding-rows") { 3 } else { 0 };
const STAR_BITS: usize = STAR_ROWS * N * 7;
pub const PK_BYTES: usize = BASE_PK + STAR_ROWS * N * 8;
pub const SK_BYTES: usize = 16 + KEY_WITNESS / 8;
pub const RESPONSE_BYTES: usize = 11 * N * 8;
const KEY_BITS: usize = 50 * N;
const V_BITS: usize = 10 * N * 7;
pub(crate) const NOISE_BITS: usize = V_BITS + N * 21;
pub(crate) const KEY_WITNESS: usize = KEY_BITS + STAR_BITS;
const ONLINE_KEY_BITS: usize = if cfg!(feature = "binding-rows") {
    10 * N + STAR_BITS
} else {
    KEY_BITS
};
pub(crate) const WITNESS: usize = ONLINE_KEY_BITS + NOISE_BITS;
pub(super) const CK2: &[u8] = b"Beasley-QFRS-v1/ck2\0";
const ROS: &[u8] = b"Beasley-QFRS-v1/ROs\0";
const ROPK: &[u8] = b"Beasley-QFRS-v1/ROpk\0";
const ROZ: &[u8] = b"Beasley-QFRS-v1/ROz\0";
const ROE: &[u8] = b"Beasley-QFRS-v1/ROE\0";
const FRESH_V: &[u8] = b"Beasley-QFRS-v1/offline-v\0";
const FRESH_U: &[u8] = b"Beasley-QFRS-v1/online-u\0";

fn words(raw: &[u8]) -> impl Iterator<Item = u64> + '_ {
    raw.chunks_exact(8)
        .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
}

pub(crate) fn check_pk(pk: &[u8]) -> Result<(), String> {
    if pk.len() != PK_BYTES
        || words(&pk[96..CK_END])
            .chain(words(&pk[BASE_PK..]))
            .any(|v| v >= Q)
    {
        return Err("invalid server public key encoding".into());
    }
    Ok(())
}

fn check_request(pk: &[u8], request: &[u8]) -> Result<(), String> {
    check_pk(pk)?;
    if request.len() != STMT_LEN
        || request[..CK_BYTES] != pk[..CK_BYTES]
        || words(&request[CK_BYTES..RING_END]).any(|v| v >= Q)
    {
        return Err("request encoding or commitment key mismatch".into());
    }
    Ok(())
}

fn check_response(response: &[u8]) -> Result<(), String> {
    if response.len() != RESPONSE_BYTES || words(response).any(|v| v >= Q) {
        return Err("invalid response encoding".into());
    }
    Ok(())
}

// c_k commits to ten binary polynomials k+, k-. The lower block uses
// message modulus 2. The signed key k = k+ - k- is used by v and u.
fn commitment(ck2: &[u8], bits: &[u8]) -> Vec<u8> {
    let mut ck = Ntt::new().apply(
        matrix(CK2, ck2, 15, 20).to_vec(),
        signed(&bits[10 * N..KEY_BITS]),
    );
    for (v, &b) in ck[5 * N..].iter_mut().zip(&bits[..10 * N]) {
        *v = add(*v, b as u64);
    }
    let mut encoded = Vec::with_capacity(15 * N * 8);
    put(&mut encoded, &ck);
    encoded
}

#[cfg(test)]
pub fn keygen() -> (Vec<u8>, Vec<u8>) {
    keygen_with_setup(random(96).as_slice().try_into().unwrap())
}

/// The input must be an independently generated, authenticated setup.
pub fn keygen_with_setup(ck: &[u8; 96]) -> (Vec<u8>, Vec<u8>) {
    let bits = sample_signs(&[5 * N, 20 * N]);
    let mut pk = ck.to_vec();
    let mut sk = random(16);
    pk.extend(commitment(&ck[64..96], &bits));
    pk.extend(xof(&[ROS, &sk].concat(), 32));
    sk.extend(pack_lsb(&bits));
    #[cfg(feature = "binding-rows")]
    {
        let mut b = star_product(&pk, &bits);
        let mut err = Vec::with_capacity(STAR_BITS);
        draw_noise(&mut b, &mut err, false, b"Beasley-QFRS-v1/binding-error\0");
        put(&mut pk, &b);
        sk.extend(pack_lsb(&err));
    }
    (pk, sk)
}

fn decode_secret(sk: &[u8], pk: &[u8]) -> Result<Vec<u8>, String> {
    if sk.len() != SK_BYTES {
        return Err("invalid secret key encoding".into());
    }
    let bits: Vec<u8> = sk[16..]
        .iter()
        .flat_map(|&b| (0..8).map(move |j| (b >> j) & 1))
        .collect();
    // The proof relation permits both 11 and 00 as signed zero.
    // A persisted secret key uses the sampler's canonical 00 only.
    for block in [&bits[..10 * N], &bits[10 * N..KEY_BITS]] {
        let (p, n) = block.split_at(block.len() / 2);
        if p.iter().zip(n).any(|(a, b)| a & b != 0) {
            return Err("noncanonical secret trit encoding".into());
        }
    }
    if xof(&[ROS, &sk[..16]].concat(), 32) != pk[CK_END..BASE_PK] {
        return Err("server key mismatch".into());
    }
    Ok(bits)
}

fn secret_bits(sk: &[u8], pk: &[u8]) -> Result<Vec<u8>, String> {
    let bits = decode_secret(sk, pk)?;
    if commitment(&pk[64..96], &bits) != pk[96..CK_END] {
        return Err("server key mismatch".into());
    }
    #[cfg(feature = "binding-rows")]
    {
        let b = star_product(pk, &bits);
        for ((a, digits), target) in b
            .iter()
            .zip(bits[KEY_BITS..].chunks_exact(7))
            .zip(words(&pk[BASE_PK..]))
        {
            let low = digits[..6]
                .iter()
                .enumerate()
                .fold(0i32, |x, (j, &bit)| x | (i32::from(bit) << j));
            let err = low - 63 * i32::from(digits[6]);
            if (digits[6] == 1 && low == 63) || add_error(*a, err) != target {
                return Err("binding row mismatch or noncanonical zero".into());
            }
        }
    }
    Ok(bits)
}

// Expand the independent public rows from authenticated setup material.
// Both A_* and CK2 use the same setup seed with disjoint SHAKE domains.
#[cfg(feature = "binding-rows")]
fn star_matrix(pk: &[u8]) -> Vec<u64> {
    expand_matrix(
        b"Beasley-QFRS-v1/binding-matrix\0",
        &pk[64..96],
        STAR_ROWS,
        5,
    )
}

#[cfg(feature = "binding-rows")]
fn star_product(pk: &[u8], bits: &[u8]) -> Vec<u64> {
    Ntt::new().apply(star_matrix(pk), signed(&bits[..10 * N]))
}

#[cfg(feature = "binding-rows")]
pub(crate) fn key_witness(pk: &[u8], sk: &[u8]) -> Result<Vec<u8>, String> {
    check_pk(pk)?;
    secret_bits(sk, pk)
}

// V_r^T is generated by the client. Transpose the 5 x 10 matrix of
// polynomials, preserving coefficient order inside each polynomial.
fn vr_from_cr(cr: &[u8]) -> Vec<u64> {
    let transposed = matrix(VR, cr, 5, 10);
    let mut a = Vec::with_capacity(50 * N);
    for i in 0..10 {
        for j in 0..5 {
            let start = (j * 10 + i) * N;
            a.extend_from_slice(&transposed[start..start + N]);
        }
    }
    a
}

// Truncated discrete Gaussian proportional to exp(-pi*x^2/s^2).
// Uniform proposal in [-beta,beta]. For each set bit j of x^2, perform
// an independent Bernoulli test with success chance exp(-pi*2^j/s^2).
// Tables round each probability down to 192 fractional bits. This is
// a finite-precision approximation. No floating point at runtime.
//
// Stream of 65536-byte SHAKE256 blocks with input
// domain || fixed-length material || LE64(block_number), starting at 0.
// For Eval the domain is ROE and material = seed || x. The two errors
// use independent OS-random seeds and separate domains.
struct Stream {
    input: Vec<u8>,
    counter: u64,
    bytes: Vec<u8>,
    at: usize,
}
impl Stream {
    fn new(tag: &[u8], material: &[u8]) -> Self {
        Self {
            input: [tag, material].concat(),
            counter: 0,
            bytes: Vec::new(),
            at: 0,
        }
    }
    fn draw(&mut self) -> u64 {
        if self.at == self.bytes.len() {
            self.bytes = xof(
                &[self.input.as_slice(), &self.counter.to_le_bytes()].concat(),
                65536,
            );
            self.at = 0;
            self.counter += 1;
        }
        self.at += 8;
        u64::from_le_bytes(self.bytes[self.at - 8..self.at].try_into().unwrap())
    }
    fn below(&mut self, threshold: &[u64; 3]) -> bool {
        // Compare most significant limb first; consume no further
        // independent random limbs once the decision is known.
        for &t in threshold {
            let r = self.draw();
            if r != t {
                return r < t;
            }
        }
        false
    }
    fn noise(&mut self, wide: bool) -> i32 {
        let (beta, table): (i32, &[[u64; 3]]) = if wide {
            ((1 << 20) - 1, &WIDE)
        } else {
            (63, &NARROW)
        };
        'proposal: loop {
            let x = (self.draw() & (2 * beta + 1) as u64) as i32 - beta;
            if x > beta {
                continue;
            }
            let mut square = (x as i64 * x as i64) as u64;
            while square != 0 {
                let j = 63 - square.leading_zeros() as usize;
                if !self.below(&table[j]) {
                    continue 'proposal;
                }
                square ^= 1 << j;
            }
            return x;
        }
    }
}

fn add_error(v: u64, x: i32) -> u64 {
    if x < 0 {
        sub(v, (-x) as u64)
    } else {
        add(v, x as u64)
    }
}

// Encode x = low - beta*sign, beta = 2^m - 1. Arbitrary binary digits
// give a value in [-beta,beta]. Zero has two legal encodings.
fn add_noise(values: &mut [u64], bits: &mut Vec<u8>, wide: bool) {
    draw_noise(values, bits, wide, if wide { FRESH_U } else { FRESH_V })
}

fn draw_noise(values: &mut [u64], bits: &mut Vec<u8>, wide: bool, domain: &'static [u8]) {
    let m = if wide { 20 } else { 6 };
    let mut stream = Stream::new(domain, &random(32));
    for v in values {
        let x = stream.noise(wide);
        *v = add_error(*v, x);
        let low = if x < 0 { x + (1 << m) - 1 } else { x };
        bits.extend((0..m).map(|j| ((low >> j) & 1) as u8));
        bits.push((x < 0) as u8);
    }
}

/// HMAC-SHA256 over the complete private slot (preq, v, e, e'). The
/// fixed-size key pair was validated before the offline tag was issued.
/// Recomputing the tag binds the exact supplied key pair after a restart.
pub(crate) fn slot_tag(sk: &[u8], pk: &[u8], data: &[u8]) -> Result<[u8; 32], String> {
    use sha2::{Digest, Sha256};
    if sk.len() != SK_BYTES || pk.len() != PK_BYTES {
        return Err("invalid server key encoding".into());
    }
    let domain = if cfg!(feature = "hash-prg") {
        b"BQFRS/HashPRG-v1/server-pending/v3\0".as_slice()
    } else if cfg!(feature = "mds") {
        b"BQFRS/MDS/server-pending/v3\0".as_slice()
    } else {
        b"BQFRS/server-pending/v3\0".as_slice()
    };
    let key = Sha256::new()
        .chain_update(super::super::LAYOUT_DOMAIN)
        .chain_update(domain)
        .chain_update(pk)
        .chain_update(sk)
        .finalize();
    let mut ipad = [0x36u8; 64];
    let mut opad = [0x5cu8; 64];
    for (i, b) in key.iter().enumerate() {
        ipad[i] ^= b;
        opad[i] ^= b;
    }
    let inner = Sha256::new()
        .chain_update(ipad)
        .chain_update(data)
        .finalize();
    Ok(Sha256::new()
        .chain_update(opad)
        .chain_update(inner)
        .finalize()
        .into())
}

/// Validate the key pair and draw both errors for one reserved c_r.
/// Split mode sends v and seals the private error bits in the pending
/// record. Merged mode passes both results directly to the response code.
pub fn preprocess(sk: &[u8], pk: &[u8], cr: &[u8]) -> Result<(Vec<u8>, Vec<u8>), String> {
    check_pk(pk)?;
    if cr.len() != CR_BYTES || words(cr).any(|v| v >= Q) {
        return Err("invalid offline c_r encoding".into());
    }
    let bits = secret_bits(sk, pk)?;
    let mut v = Ntt::new().apply(vr_from_cr(cr), signed(&bits[..10 * N]));
    let mut ebits = Vec::with_capacity(NOISE_BITS);
    add_noise(&mut v, &mut ebits, false);
    // e' is independent of C_x. Its signed digits suffice for both the
    // proof witness and reconstructing the noise for u after a restart.
    add_noise(&mut [0; N], &mut ebits, true);
    let mut encoded = Vec::with_capacity(10 * N * 8);
    put(&mut encoded, &v);
    Ok((encoded, ebits))
}

/// Compute u and the private R2 witness after request verification and
/// durable slot consumption. Both paths rely on the c_k check in preprocess.
/// Split mode authenticates the pending record under the same (sk, pk).
/// Merged mode uses the just-checked key and errors in the same call.
pub(crate) fn respond_authenticated(
    sk: &[u8],
    pk: &[u8],
    request: &[u8],
    ebits: &[u8],
) -> Result<(Vec<u8>, Vec<u8>), String> {
    check_request(pk, request)?;
    if ebits.len() != NOISE_BITS || ebits.iter().any(|&b| b > 1) {
        return Err("invalid offline error bits".into());
    }
    let mut bits = decode_secret(sk, pk)?;
    #[cfg(feature = "binding-rows")]
    bits.drain(10 * N..KEY_BITS);
    bits.reserve_exact(NOISE_BITS);
    bits.extend_from_slice(ebits);
    let k = signed(&bits[..10 * N]);
    let mut u = Ntt::new().apply(words(&request[CK_BYTES..CR_START]).collect(), k);
    for (a, digits) in u.iter_mut().zip(ebits[V_BITS..].chunks_exact(21)) {
        let low = digits[..20]
            .iter()
            .enumerate()
            .fold(0i32, |v, (j, &bit)| v | (i32::from(bit) << j));
        *a = add_error(*a, low - i32::from(digits[20]) * ((1 << 20) - 1));
    }
    let mut encoded = Vec::with_capacity(N * 8);
    put(&mut encoded, &u);
    Ok((encoded, bits))
}

// Both online modes continue to verify v[10] and u[1]. With a certified key,
// the three b_* equations replace all 15 commitment equations online.
pub fn project2(
    pk: &[u8],
    request: &[u8],
    response: &[u8],
    alpha: E,
    gamma: E,
) -> Result<(Vec<E>, E), String> {
    check_request(pk, request)?;
    check_response(response)?;
    project_rows::<false>(pk, request, response, alpha, gamma)
}

/// The certificate uses k+,k-,rho_k+,rho_k-,e_* and checks c_k[15] || b_*[3].
#[cfg(feature = "binding-rows")]
pub(crate) fn project_key(pk: &[u8], alpha: E, gamma: E) -> Result<(Vec<E>, E), String> {
    check_pk(pk)?;
    project_rows::<true>(pk, &[], &[], alpha, gamma)
}

// Equation order is c_k (when present), b_* (when present), then v and u
// (online only). All use the very same ten binary key polynomials.
fn project_rows<const CERTIFICATE: bool>(
    pk: &[u8],
    request: &[u8],
    response: &[u8],
    alpha: E,
    gamma: E,
) -> Result<(Vec<E>, E), String> {
    if alpha.into_iter().chain(gamma).any(|x| x >= Q) {
        return Err("noncanonical server challenge".into());
    }
    let ck_rows = if CERTIFICATE || STAR_ROWS == 0 { 15 } else { 0 };
    let rows = ck_rows + STAR_ROWS + if CERTIFICATE { 0 } else { 11 };
    let len = if CERTIFICATE { KEY_WITNESS } else { WITNESS };
    let mut powers_gamma = [[1, 0]; 26];
    let weights = &mut powers_gamma[..rows];
    for j in 1..rows {
        weights[j] = times(gamma, weights[j - 1]);
    }
    let mut powers = [[1, 0]; N];
    for j in 1..N {
        powers[j] = times(alpha, powers[j - 1]);
    }
    let modulus = plus([1, 0], times(alpha, powers[N - 1]));
    let mut target = [0, 0];
    let rhs = pk[96..96 + ck_rows * N * 8]
        .chunks_exact(8 * N)
        .chain(pk[BASE_PK..].chunks_exact(8 * N))
        .chain(response.chunks_exact(8 * N));
    for (row, &weight) in rhs.zip(weights.iter()) {
        let eval = words(row)
            .zip(&powers)
            .fold([0, 0], |acc, (v, &a)| plus(acc, scale(a, v)));
        target = plus(target, times(weight, eval));
    }
    let mut c = vec![[0; 2]; len];
    #[cfg(feature = "binding-rows")]
    let mut key_matrix = star_matrix(pk);
    #[cfg(not(feature = "binding-rows"))]
    let mut key_matrix = Vec::new();
    if !CERTIFICATE {
        let vr = vr_from_cr(&request[CR_START..DX_START]);
        if key_matrix.is_empty() {
            key_matrix = vr;
        } else {
            key_matrix.extend(vr);
        }
        key_matrix.extend(words(&request[CK_BYTES..CR_START]));
    }
    adjoint(
        &key_matrix,
        &weights[ck_rows..],
        alpha,
        modulus,
        &mut c[..10 * N],
    );
    let mut next = 10 * N;
    if ck_rows != 0 {
        adjoint(
            &matrix(CK2, &pk[64..96], 15, 20),
            &weights[..15],
            alpha,
            modulus,
            &mut c[10 * N..KEY_BITS],
        );
        for (poly, &weight) in c[..10 * N].chunks_exact_mut(N).zip(&weights[5..15]) {
            for (v, &a) in poly.iter_mut().zip(&powers) {
                *v = plus(*v, times(a, weight));
            }
        }
        next = KEY_BITS;
    }
    // b_* and v both have narrow errors. Only the final u has a wide one.
    for (i, &weight) in weights[ck_rows..].iter().enumerate() {
        let m = if i < STAR_ROWS + 10 { 6 } else { 20 };
        for &p in &powers {
            let unit = times(weight, p);
            let mut f = unit;
            for _ in 0..m {
                c[next] = f;
                f = plus(f, f);
                next += 1;
            }
            c[next] = minus(unit, f); // -(2^m-1)
            next += 1;
        }
    }
    debug_assert_eq!(next, len);
    Ok((c, target))
}

fn round(a: u64) -> u8 {
    (((2 * a as u128 + (Q / 2) as u128) / Q as u128) & 1) as u8
}

// ROpk expands to one uniform polynomial. Its additive dither is common
// to Eval and Finalize. ROz hashes the 512 resulting bits in LE order.
fn output(x: &[u8; 16], pk: &[u8], v: &[u64]) -> Vec<u8> {
    let uniform = expand_matrix(ROPK, &[x.as_slice(), pk].concat(), 1, 1);
    let z: Vec<u8> = v
        .iter()
        .zip(uniform)
        .map(|(&a, b)| round(add(a, b)))
        .collect();
    xof(&[ROZ, x, &pack_lsb(&z), pk].concat(), 16)
}

pub fn eval(x: &[u8; 16], pk: &[u8], sk: &[u8]) -> Result<Vec<u8>, String> {
    check_pk(pk)?;
    let bits = secret_bits(sk, pk)?;
    let h = hash_words(&xof(x, H / 8), &pk[..32]);
    let mut v = Ntt::new().apply(h, signed(&bits[..10 * N]));
    let mut stream = Stream::new(ROE, &[&sk[..16], x].concat());
    for a in &mut v {
        *a = add_error(*a, stream.noise(true));
    }
    Ok(output(x, pk, &v))
}

/// Finalize after validating the client state and the proof for v || u.
/// Only the two sign blocks of R are needed from the client witness.
pub fn finalize(
    x: &[u8; 16],
    pk: &[u8],
    r_bits: &[u8],
    response: &[u8],
) -> Result<Vec<u8>, String> {
    check_pk(pk)?;
    check_response(response)?;
    if r_bits.len() != R_SIGN_BITS || r_bits.iter().any(|&x| x > 1) {
        return Err("invalid client blinding bits".into());
    }
    let product = Ntt::new().apply(words(&response[..10 * N * 8]).collect(), signed(r_bits));
    let z: Vec<_> = words(&response[10 * N * 8..])
        .zip(product)
        .map(|(a, b)| sub(a, b))
        .collect();
    Ok(output(x, pk, &z))
}

// Entry j = floor(2^192 exp(-pi*2^j/s^2)), most significant limb first.
// s = 10
const NARROW: [[u64; 3]; 12] = [
    [0xf815216a6f3d7a42, 0x924f4bedf30280e1, 0x9a3065eea15c34fe],
    [0xf068f27cb759f9e5, 0x332a6bc2501af438, 0x04106e7358101ddf],
    [0xe1c4f1afc2cdb511, 0x091a4a2f0d5b47cb, 0xda598db99cac1567],
    [0xc71bc859edbc48b8, 0x6c7a32cf8e4a6fff, 0xe842ba21aff539e5],
    [0x9adc347faf5f81d3, 0x6addbfa01fbd37e8, 0x82586699b9c6368f],
    [0x5dadac93e5387347, 0xc596e1fcc81e9f1e, 0x2668369bf255ef5a],
    [0x2247a53628c5e382, 0xdb8b8ebfcecfe02b, 0xcd7d3d93fb78cb76],
    [0x04971bef717e0a37, 0x4627f39b7c6a3e00, 0x0a8ec1117f22a8f9],
    [0x00151211731034e7, 0x793541d2840c71a3, 0x4425a60c1ef8de5f],
    [0x000001bbf8235607, 0x7149071501a1dce6, 0xe59c9df529839bc2],
    [0x00000000000301f4, 0xbad03951212dfab8, 0xbdfca2b4dcf01b65],
    [0x0000000000000000, 0x000000090bc0344b, 0x9d99e8a490d1cb1a],
];
// s = 131072
const WIDE: [[u64; 3]; 40] = [
    [0xffffffff36f0255e, 0x2d8c30f21fa559f7, 0x88e5ce9ef1be5476],
    [0xfffffffe6de04abc, 0xf9024831b573395c, 0xbf0a863baa50bc71],
    [0xfffffffcdbc0957c, 0x69ac2997536ed2df, 0x531605e0bbf78274],
    [0xfffffff9b7812b02, 0xb1f6b7eec83179e4, 0x4943576b27c23c1d],
    [0xfffffff36f02562c, 0xde6702620f44e226, 0x860ab1957a42cff9],
    [0xffffffe6de04acf7, 0xa6b44af5e6a6814e, 0xfc15e9fecd5003b1],
    [0xffffffcdbc095c66, 0xf5018fb1526967e5, 0x5342f20ea7c96ab2],
    [0xffffff9b7812c2ac, 0x88660e6bdea53dcd, 0xa30b0c5589c42af4],
    [0xffffff36f025acd3, 0x8a501895d0efe95e, 0xff4503fda1a1921c],
    [0xfffffe6de04bf790, 0xfa721ced68a22039, 0x32ca4445b0c40f69],
    [0xfffffcdbc09a66c9, 0x8a3bcf2f02a0b3da, 0x4a8fda347ac02823],
    [0xfffff9b7813eac31, 0x5a55262ccc35a99b, 0xdc9e27f1e12165ac],
    [0xfffff36f02a4d2db, 0x501a00d9aed560b6, 0x81f4104de981f730],
    [0xffffe6de05e78f95, 0x2dbf932a740cf712, 0x41b5a707ec1cf78a],
    [0xffffcdbc0e46c685, 0x9014bcd59a0297b8, 0xb675b398f0bb3666],
    [0xffff9b78266c297f, 0xe5cfa7b655fd5e5c, 0x54ad1e1a8910b538],
    [0xffff36f07452bd12, 0x7e0b9603472fdc51, 0x53db96b037ea7d85],
    [0xfffe6de1868ee46c, 0xb9b395df09136142, 0xbf923f9e1e284a27],
    [0xfffcdbc584c181e1, 0x5e2049151ccfdb15, 0x491c73adc40d4241],
    [0xfff9b794e802673f, 0x58173d438c7788c4, 0xcadb7b8b6356c348],
    [0xfff36f51498658ad, 0x8f5ff59969fe53e3, 0xfb66b4eb04798eba],
    [0xffe6df407532d148, 0x3a27e0b1c44af3b6, 0xbd3c70595c52a2af],
    [0xffcdc0f853ff30a7, 0x494fe81ae256435c, 0xd6d0980da13a5a69],
    [0xff9b8bcd56825882, 0xd2f14463a0fd6673, 0x496dc9e4396d0e60],
    [0xff373f05a9570ed1, 0x04c3bed50b3c0833, 0xee33572c7c098ec8],
    [0xfe6f1b796b4dfc65, 0xac0385f5feb5f22c, 0x2573015aa30251de],
    [0xfce0aabdc72ca4b3, 0xb1727c06762733bf, 0x1cacfd916f690422],
    [0xf9cb1550de1d0b98, 0xfd70355e394b5e9a, 0x536dc74428ad0368],
    [0xf3bcb092201b209c, 0x586af461b684d50b, 0x832076835aa2f489],
    [0xe80fc249395be74e, 0xa54bdff755463336, 0x3084bccb93077502],
    [0xd25c911d0ffe5be4, 0xb4a8103516c8277e, 0xb0e93ab4f84edb97],
    [0xacdbff8c4d62bd00, 0x097f455957f724a6, 0x4bc84ec16a470277],
    [0x74b85c73c121e3f6, 0xdabc9bade9b3543d, 0x7fc056b3c45ab71a],
    [0x3537988deecfbe76, 0xdb15b76c4197d1a9, 0xa685de2d6822360e],
    [0x0b10113dacc77c68, 0xaf95031954b0f9bf, 0xbadfb655d47f5b1f],
    [0x007a627d75b7fd6e, 0xd6609cb95b056da3, 0xe738ac2a5a0fc076],
    [0x00003a8205787efa, 0x977c60585250c8f8, 0xedfcc0c49db8ba1c],
    [0x000000000d5f2c84, 0x280870d349ce61c8, 0xa2884fdc5542d3a7],
    [0x0000000000000000, 0x00b2cde77de443b5, 0x680f5be747daf27a],
    [0x0000000000000000, 0x0000000000000000, 0x00007ce2fb87a262],
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gaussian_stream_known_answers() {
        // Independent Python hashlib.shake_256 + Decimal reference,
        // checking both sides of multiple 65536-byte block boundaries.
        let material: Vec<u8> = (0..32).collect();
        for (tag, wide, first, last) in [
            (FRESH_V, false, [2, 3, 3, 1], [-4, -3, 2, -5]),
            (
                ROE,
                true,
                [25977, -62720, 119246, 63119],
                [11084, -11421, 45476, -20213],
            ),
        ] {
            let mut s = Stream::new(tag, &material);
            let draws: Vec<_> = (0..1024).map(|_| s.noise(wide)).collect();
            assert_eq!(draws[..4], first);
            assert_eq!(draws[1020..], last);
        }
    }

    #[test]
    fn rounding_boundaries() {
        let t = Q / 4; // q=4t+1
        for (x, b) in [
            (0, 0),
            (t, 0),
            (t + 1, 1),
            (3 * t, 1),
            (3 * t + 1, 0),
            (Q - 1, 0),
        ] {
            assert_eq!(round(x), b);
        }
    }

    #[test]
    fn slot_key_and_data_binding() {
        let (pk, sk) = keygen();
        // Include the public fragment of d_0 in the split pending record.
        let preq_len = CR_BYTES + DX_BYTES - DX_INPUT_BYTES;
        let noise_start = preq_len + 10 * RING_BYTES;
        let data = vec![0u8; noise_start + NOISE_BITS / 8];
        let tag = slot_tag(&sk, &pk, &data).unwrap();
        for i in [0, 16, SK_BYTES - 1] {
            let mut bad = sk.clone();
            bad[i] ^= 1;
            assert_ne!(tag, slot_tag(&bad, &pk, &data).unwrap());
        }
        for i in [0, 96, PK_BYTES - 1] {
            let mut bad = pk.clone();
            bad[i] ^= 1;
            assert_ne!(tag, slot_tag(&sk, &bad, &data).unwrap());
        }
        for i in [
            0,
            CR_BYTES,
            preq_len - 1,
            preq_len,
            noise_start,
            data.len() - 1,
        ] {
            let mut bad = data.clone();
            bad[i] ^= 1;
            assert_ne!(tag, slot_tag(&sk, &pk, &bad).unwrap());
        }
        assert!(slot_tag(&sk[1..], &pk, &data).is_err());
        assert!(slot_tag(&sk, &pk[1..], &data).is_err());
    }
    #[test]
    #[cfg(feature = "binding-rows")]
    fn key_projection_and_consistency() {
        let (pk, sk) = keygen();
        let bits = key_witness(&pk, &sk).unwrap();
        assert_eq!(bits.len(), 36352);
        let gamma = [0x7654321, 0x123456];
        let alpha = [0x718191, 0xff2212];
        let dot = |c: &[E]| {
            c.iter()
                .zip(&bits)
                .fold([0, 0], |z, (&a, &b)| plus(z, scale(a, b as u64)))
        };
        for a in [alpha, [0, 0], [pow(7, (Q - 1) / (2 * N as u64)), 0]] {
            let (c, y) = project_key(&pk, a, gamma).unwrap();
            assert_eq!(c.len(), bits.len());
            assert_eq!(dot(&c), y);
        }
        for offset in [96, BASE_PK, BASE_PK + 8 * N, BASE_PK + 16 * N] {
            let mut bad = pk.clone();
            let v = words(&bad[offset..]).next().unwrap();
            bad[offset..offset + 8].copy_from_slice(&add(v, 1).to_le_bytes());
            let (c, y) = project_key(&bad, alpha, gamma).unwrap();
            assert_ne!(dot(&c), y);
            assert!(key_witness(&bad, &sk).is_err());
            bad[offset..offset + 8].copy_from_slice(&Q.to_le_bytes());
            assert!(project_key(&bad, alpha, gamma).is_err());
        }
        let mut bad = sk.clone();
        bad[16 + KEY_BITS / 8] ^= 1;
        assert!(key_witness(&pk, &bad).is_err());
        assert!(project_key(&pk[..BASE_PK], alpha, gamma).is_err());
        assert!(project_key(&pk, [Q, 0], gamma).is_err());
    }

    #[test]
    fn r2_projection_and_evaluation() {
        let (pk, sk) = keygen();
        assert_eq!(
            pk.len(),
            if cfg!(feature = "binding-rows") {
                73856
            } else {
                61568
            }
        );
        assert_eq!(
            sk.len(),
            if cfg!(feature = "binding-rows") {
                4560
            } else {
                3216
            }
        );
        let ck: &[u8; 64] = pk[..64].try_into().unwrap();
        let (cr, rar, prebits, d0) = super::super::preprocess(ck);
        assert_eq!(cr.len(), CR_BYTES);
        let (v, ebits) = super::preprocess(&sk, &pk, &cr).unwrap();
        assert_eq!(v.len(), 40960);
        assert_eq!(ebits.len(), 46592);
        let x = [0xab; 16];
        let (req, suf) = request_online(&x, &xof(&x, H / 8), ck, &cr, &rar, &prebits, &d0);
        let (u, bits) = respond_authenticated(&sk, &pk, &req, &ebits).unwrap();
        assert_eq!(u.len(), 4096);
        assert!(bits[ONLINE_KEY_BITS..] == ebits);
        let res = [v, u].concat();
        assert_eq!(res.len(), 45056);
        assert_eq!(
            bits.len(),
            if cfg!(feature = "binding-rows") {
                62464
            } else {
                72192
            }
        );
        assert!(bits.iter().all(|&b| b <= 1));
        let alpha = [0x718191, 0xff2212];
        let gamma = [0x7654321, 0x123456];
        let dot = |c: &[E]| {
            c.iter()
                .zip(&bits)
                .fold([0, 0], |z, (&a, &b)| plus(z, scale(a, b as u64)))
        };
        for a in [alpha, [0, 0], [pow(7, (Q - 1) / (2 * N as u64)), 0]] {
            let (c, y) = project2(&pk, &req, &res, a, gamma).unwrap();
            assert_eq!(c.len(), bits.len());
            assert!(dot(&c) == y);
        }
        #[cfg(feature = "binding-rows")]
        for offset in [BASE_PK, BASE_PK + 8 * N, BASE_PK + 16 * N] {
            let mut bad = pk.clone();
            let w = words(&bad[offset..]).next().unwrap();
            bad[offset..offset + 8].copy_from_slice(&add(w, 1).to_le_bytes());
            let (c, y) = project2(&bad, &req, &res, alpha, gamma).unwrap();
            assert_ne!(dot(&c), y);
        }
        let value = eval(&x, &pk, &sk).unwrap();
        assert_eq!(value.len(), 16);
        assert!(eval(&x, &pk, &sk).unwrap() == value);
        assert!(finalize(&x, &pk, &suf[..20 * N], &res).unwrap() == value);

        let mut bad = res.clone();
        let a = u64::from_le_bytes(bad[..8].try_into().unwrap());
        bad[..8].copy_from_slice(&add(a, 1).to_le_bytes());
        let (c, y) = project2(&pk, &req, &bad, alpha, gamma).unwrap();
        assert!(dot(&c) != y);
        bad[..8].copy_from_slice(&Q.to_le_bytes());
        assert!(project2(&pk, &req, &bad, alpha, gamma).is_err());
        assert!(project2(&pk, &req, &res, alpha, [Q, 0]).is_err());
        let mut wrong_sk = sk.clone();
        wrong_sk[0] ^= 1;
        assert!(eval(&x, &pk, &wrong_sk).is_err());
        wrong_sk = sk.clone();
        wrong_sk[16] ^= 1;
        assert!(super::preprocess(&wrong_sk, &pk, &cr).is_err());
        assert!(finalize(&x, &pk, &suf, &res).is_err());
        let mut bad_r = suf[..20 * N].to_vec();
        bad_r[0] = 2;
        assert!(finalize(&x, &pk, &bad_r, &res).is_err());
        let mut altered = req.clone();
        altered[0] ^= 1;
        assert!(respond_authenticated(&sk, &pk, &altered, &ebits).is_err());
        let mut bad_e = ebits.clone();
        bad_e[0] = 2;
        assert!(respond_authenticated(&sk, &pk, &req, &bad_e).is_err());
        assert!(respond_authenticated(&sk, &pk, &req, &ebits[1..]).is_err());
        let mut bad_cr = cr;
        bad_cr[..8].copy_from_slice(&Q.to_le_bytes());
        assert!(super::preprocess(&sk, &pk, &bad_cr).is_err());
        assert!(super::preprocess(&sk, &pk, &bad_cr[1..]).is_err());
    }
}
