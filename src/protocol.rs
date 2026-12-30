//! Figure 2. Public inputs cross the role boundary as byte strings. Private
//! witnesses, the replay set and the client's unblinding state stay local.
use super::{
    bits, encoding::*, keccak, params::*, prove_core, random, ring, sampler, secret, verify_core,
    xof, Res, Role,
};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::time::Instant;

/// The transparent setup is serialized as two 32-byte seeds. A party can
/// expand both keys once and reuse their coefficient and NTT representations.
pub struct Setup {
    seeds: [u8; 64],
    keys: [CommitmentKey; 2],
}
impl Setup {
    pub fn from_seed(seeds: [u8; 64]) -> Self {
        let keys = [Role::Client, Role::Server].map(|role| {
            let start = 32 * role as usize;
            CommitmentKey::new(role, &seeds[start..start + 32])
        });
        Self { seeds, keys }
    }
    pub fn to_bytes(&self) -> [u8; 64] {
        self.seeds
    }
    pub(super) fn seed(&self, role: Role) -> &[u8] {
        let start = 32 * role as usize;
        &self.seeds[start..start + 32]
    }
    pub(super) fn key(&self, role: Role) -> &CommitmentKey {
        &self.keys[role as usize]
    }
}

/// Public precomputations are local to one role. Their defining seeds are
/// checked against the serialized statement in the common projection path.
#[derive(Clone, Copy)]
pub(super) struct Matrices<'a> {
    pub pp: &'a Setup,
    pub vr: &'a RequestMatrix,
}
pub type Input = [u8; 16];
pub type Output = [u8; 32];
pub struct ClientState {
    x: Input,
    r: Vec<i64>,
    vr: RequestMatrix,
}
pub struct Server {
    key: Vec<i64>,
    rho: Vec<i64>,
    seed: Vec<u8>,
    pk: Vec<u8>,
    seen: HashSet<[u8; 32]>,
    count: u128,
}

#[derive(Default)]
pub struct Costs {
    pub prove1: u128,
    pub verify1: u128,
    pub lattice: u128,
    pub prove2: u128,
    pub verify2: u128,
}
pub fn setup() -> Setup {
    Setup::from_seed(random(64).try_into().unwrap())
}
pub fn keygen(pp: &Setup) -> Server {
    let key = sampler::ternary(M * N);
    let rho = sampler::ternary(K2 * N);
    let seed = random(32);
    let mut pk = pp.key(Role::Server).commit(&signs(&key), &rho);
    pk.extend(xof(&[b"Beasley/v1/ROs".as_slice(), &seed].concat(), 32));
    Server {
        key,
        rho,
        seed,
        pk,
        seen: HashSet::new(),
        count: 0,
    }
}

fn check_pk(pk: &[u8]) -> Res<()> {
    if pk.len() != PK {
        return Err("incorrect public key length".into());
    }
    decode(&pk[..C2], QS[0])?;
    Ok(())
}
pub fn request(pp: &Setup, x: Input, cost: &mut Costs) -> Res<(ClientState, Vec<u8>)> {
    let r = sampler::ternary(2 * M * N);
    let rho = sampler::ternary(K1 * N);
    let planes = signs(&r);
    let mut message_bits = planes.clone();
    message_bits.extend(bits(&x));
    let c1 = pp.key(Role::Client).commit(&message_bits, &rho);
    let shake = xof(&x, OUT_BITS / 8);
    let vr = RequestMatrix::new(&c1);
    let mut req = c1;
    for (i, &q) in QS.iter().enumerate() {
        let mut cx = ring::apply(q, &vr.transposed(i), &lift(q, &r));
        for (a, b) in cx.iter_mut().zip(message(&shake, i)) {
            *a = ring::add(q, *a, b);
        }
        req.extend(encode(&cx));
    }
    let start = Instant::now();
    let (trace, last) = keccak::packed_trace(&x);
    if keccak::squeeze(&last) != shake {
        return Err("SHAKE256 trace mismatch".into());
    }
    let mut data = Vec::with_capacity(Role::Client.bits());
    data.extend(bits(&x));
    for block in last.chunks_exact(keccak::STRIDE).take(BLOCKS) {
        data.extend_from_slice(&block[..1600]);
    }
    data.extend(planes);
    data.extend(signs(&rho));
    let statement = [pp.seed(Role::Client), &req].concat();
    let witness = secret(Role::Client, trace, data)?;
    let (proof, _) = prove_core(&statement, Role::Client, &witness, Matrices { pp, vr: &vr })?;
    cost.prove1 = start.elapsed().as_nanos();
    req.extend(proof);
    Ok((ClientState { x, r, vr }, req))
}

const CAP: u128 = if RNS { 1 << 64 } else { 1 << 32 };
impl Server {
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    /// Accept only after public verification. Exclusive access makes checking
    /// and recording the commitment atomic in this in-memory prototype.
    pub fn blind_eval(
        &mut self,
        pp: &Setup,
        request: &[u8],
        prove: bool,
        cost: &mut Costs,
    ) -> Res<Vec<u8>> {
        let (req, proof) = request.split_at_checked(REQ).ok_or("short request")?;
        let (c1, cx) = req.split_at(C1);
        let start = Instant::now();
        let vr = RequestMatrix::new(c1);
        let statement = [pp.seed(Role::Client), req].concat();
        verify_core(&statement, Role::Client, proof, Matrices { pp, vr: &vr })?;
        cost.verify1 = start.elapsed().as_nanos();
        if self.count >= CAP {
            return Err("per-key cap reached".into());
        }
        if !self.seen.insert(Sha256::digest(c1).into()) {
            return Err("repeated commitment".into());
        }
        self.count += 1;
        let start = Instant::now();
        let e = sampler::small(2 * M * N);
        let ep = sampler::wide(N, LOG_S1);
        let mut response = Vec::with_capacity(RESP);
        for (i, &q) in QS.iter().enumerate() {
            let key = lift(q, &self.key);
            let mut vals = ring::apply(q, &vr.rows[i], &key);
            let row = decode(&cx[i * M * POLY..(i + 1) * M * POLY], q)?;
            vals.extend(ring::apply(q, &row, &key));
            for (v, &noise) in vals.iter_mut().zip(e.iter().chain(&ep)) {
                *v = ring::add(q, *v, residue(q, noise));
            }
            response.extend(encode(&vals));
        }
        cost.lattice = start.elapsed().as_nanos();
        if prove {
            let start = Instant::now();
            let mut data = signs(&self.key);
            data.extend(signs(&self.rho));
            noise_bits(&mut data, &e, 8);
            noise_bits(&mut data, &ep, WIDE);
            let witness = secret(Role::Server, Vec::new(), data)?;
            let statement = [pp.seed(Role::Server), &self.pk[..C2], req, &response].concat();
            let (proof, _) =
                prove_core(&statement, Role::Server, &witness, Matrices { pp, vr: &vr })?;
            cost.prove2 = start.elapsed().as_nanos();
            response.extend(proof);
        }
        Ok(response)
    }

    pub fn eval(&self, x: &Input) -> Output {
        let shake = xof(x, OUT_BITS / 8);
        let coins = [b"Beasley/v1/ROE".as_slice(), &self.seed, x].concat();
        let e = sampler::deterministic_wide(N, LOG_S1, &coins);
        let mut values = Vec::with_capacity(LIMBS);
        for (i, &q) in QS.iter().enumerate() {
            let mut v = ring::apply(q, &message(&shake, i), &lift(q, &self.key));
            for (a, &b) in v.iter_mut().zip(&e) {
                *a = ring::add(q, *a, residue(q, b));
            }
            values.push(v);
        }
        output(x, &self.pk, values)
    }
}

/// Verification is selected by the caller, never by the presence of bytes.
pub fn finalize(
    pp: &Setup,
    pk: &[u8],
    st: ClientState,
    req: &[u8],
    resp: &[u8],
    verify: bool,
    cost: &mut Costs,
) -> Res<Output> {
    check_pk(pk)?;
    let (data, proof) = resp.split_at_checked(RESP).ok_or("short response")?;
    if verify {
        let start = Instant::now();
        let stmt = [
            pp.seed(Role::Server),
            &pk[..C2],
            req.get(..REQ).ok_or("short request")?,
            data,
        ]
        .concat();
        verify_core(&stmt, Role::Server, proof, Matrices { pp, vr: &st.vr })?;
        cost.verify2 = start.elapsed().as_nanos();
    } else if !proof.is_empty() {
        return Err("unexpected data in semi-honest reply".into());
    }
    let mut values = Vec::with_capacity(LIMBS);
    for (i, &q) in QS.iter().enumerate() {
        let len = (2 * M + 1) * POLY;
        let vu = decode(&data[i * len..(i + 1) * len], q)?;
        let (v, u) = vu.split_at(2 * M * N);
        let mut prod = ring::apply(q, &lift(q, &st.r), v);
        for (w, &b) in prod.iter_mut().zip(u) {
            *w = ring::sub(q, b, *w);
        }
        values.push(prod);
    }
    Ok(output(&st.x, pk, values))
}

fn output(x: &Input, pk: &[u8], mut values: Vec<Vec<u64>>) -> Output {
    let seed = [x.as_slice(), pk].concat();
    for (i, &q) in QS.iter().enumerate() {
        for (v, a) in values[i].iter_mut().zip(expand(b"ROpk", &seed, i, N)) {
            *v = ring::add(q, *v, a);
        }
    }
    // Reconstruct the canonical residue before rounding. Rounding a limb
    // independently would give a different PRF.
    let q0 = QS[0];
    let q1 = QS[LIMBS - 1];
    let inv = if RNS {
        ring::pow(q1, q0 % q1, q1 - 2)
    } else {
        0
    };
    let modulus = QS.iter().map(|&v| v as u128).product::<u128>();
    let mut z = [0u8; 32];
    for i in 0..256 {
        let v = values[0][i];
        let mut word = v as u128;
        if RNS {
            let delta = ring::sub(q1, values[1][i], v % q1);
            word += q0 as u128 * ring::mul(q1, delta, inv) as u128;
        }
        let bit = (4 * word > modulus && 4 * word < 3 * modulus) as u8;
        z[i / 8] |= bit << (i % 8);
    }
    xof(&[b"Beasley/v1/ROz".as_slice(), x, &z, pk].concat(), 32)
        .try_into()
        .unwrap()
}

/// Exercise cap handling with a valid proof without issuing 2^64 queries.
pub(super) fn test_cap(server: &mut Server, pp: &Setup, req: &[u8]) -> Res<()> {
    server.count = CAP;
    if server
        .blind_eval(pp, req, true, &mut Costs::default())
        .as_ref()
        .err()
        .map(String::as_str)
        != Some("per-key cap reached")
    {
        return Err("query cap check failed".into());
    }
    Ok(())
}
