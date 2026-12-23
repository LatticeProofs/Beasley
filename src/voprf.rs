//! Split VOPRF following LeOPaRd Figures 8-9. The merged variant shares
//! the proof relations and the server replay ledger. Keep one durable ledger
//! per key. A split pending file contains private, single-use state.
use super::lattice::{
    pack_lsb, CK_BYTES, CX_BYTES, DX_BYTES, DX_HEAD_BYTES, DX_INPUT_BYTES, DX_INPUT_END,
    DX_INPUT_START, R_SIGN_BITS,
};
use super::*;
#[path = "merged.rs"]
pub mod merged;
use sha2::{Digest as Hash, Sha256};
use std::{
    fs::{self, DirBuilder, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::Path,
};
const SLOT_DOMAIN: &[u8] = if cfg!(feature = "hash-prg") {
    b"BQFRS/HashPRG-v1/split-slot/v1"
} else if cfg!(feature = "mds") {
    b"BQFRS/MDS/split-slot/v1"
} else {
    b"BQFRS/split-slot/v1"
};
const PENDING_DOMAIN: &[u8] = if cfg!(feature = "hash-prg") {
    b"BQFRS/HashPRG-v1/pending/v2"
} else if cfg!(feature = "mds") {
    b"BQFRS/MDS/pending/v2"
} else {
    b"BQFRS/pending/v2"
};
const STATE_DOMAIN: &[u8] = if cfg!(feature = "hash-prg") {
    b"BQFRS/HashPRG-v1/split-client-state/v2"
} else if cfg!(feature = "mds") {
    b"BQFRS/MDS/split-client-state/v2"
} else {
    b"BQFRS/split-client-state/v2"
};

const RING: usize = lattice::RING_BYTES;
const DIGEST_BYTES: usize = 32;
pub const MAX_PACKET: usize = 400_000;
pub const SETUP: usize = 96;

// Public packet lengths in bytes, excluding the proof.
pub const CR: usize = lattice::CR_BYTES;
// Offline: c_r and any public d_0 fragment. The joint layout only sends c_r.
pub const PREQ: usize = CR + DX_BYTES - DX_INPUT_BYTES;
pub const PREP: usize = 10 * RING;

// Online: j, C_x and either 128 masked coefficients or the 16-byte XOR.
pub const RAW_REQUEST: usize = DIGEST_BYTES + CX_BYTES + DX_INPUT_BYTES;
pub const RAW_RESPONSE: usize = RING; // u

// Both modes retain x || packed(R+, R-) for finalization. Split mode
// also retains the offline public packets. The last field binds the state
// to the exact request, with separate domains for each mode.
const INPUT_BYTES: usize = INPUT_BITS / 8;
const R_SIGN_BYTES: usize = R_SIGN_BITS / 8;
const STATE_PREFIX: usize = INPUT_BYTES + R_SIGN_BYTES;
pub const STATE: usize = STATE_PREFIX + PREQ + PREP + DIGEST_BYTES;

// Pending payloads exclude the trailing digest or authentication tag.
const CLIENT_PRE: usize = CR + CX_BYTES + DX_BYTES + EXTRA / 8;
const SERVER_PRE: usize = PREQ + PREP + server::NOISE_BITS / 8;

fn canonical(a: &[u8], n: usize) -> Res<()> {
    if a.len() != n
        || a.chunks_exact(8)
            .any(|b| u64::from_le_bytes(b.try_into().unwrap()) >= tree::Q)
    {
        return Err("noncanonical ring payload".into());
    }
    Ok(())
}
fn ck(pk: &[u8]) -> &[u8; CK_BYTES] {
    pk[..CK_BYTES].try_into().unwrap()
}
fn check_encoding(setup: &[u8], pk: &[u8]) -> Res<()> {
    if setup.len() != SETUP || pk.len() != PK || setup != &pk[..SETUP] {
        return Err("untrusted setup or malformed public key".into());
    }
    server::check_pk(pk)
}

#[cfg(feature = "binding-rows")]
#[path = "certificate.rs"]
mod certificate;
#[cfg(feature = "binding-rows")]
pub use certificate::{certify_key, validate_key};

fn check_pk(setup: &[u8], pk: &[u8]) -> Res<()> {
    check_encoding(setup, pk)?;
    #[cfg(feature = "binding-rows")]
    if !certificate::validated(pk) {
        return Err("call validate_key with the issuer certificate first".into());
    }
    Ok(())
}
fn hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(LAYOUT_DOMAIN);
    for b in parts {
        h.update(b)
    }
    h.finalize().into()
}
// Keep the same replay identity: replacing the input-independent fragment
// must not produce a second slot for the same c_r under this public key.
fn index(pk: &[u8], cr: &[u8]) -> [u8; 32] {
    debug_assert_eq!(cr.len(), CR);
    hash(&[SLOT_DOMAIN, pk, cr])
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|v| format!("{v:02x}")).collect()
}
fn io(e: std::io::Error) -> String {
    e.to_string()
}
fn sync(dir: &Path) -> Res<()> {
    File::open(dir).and_then(|d| d.sync_all()).map_err(io)
}
fn create_slot(dir: &Path) -> Res<()> {
    DirBuilder::new().mode(0o700).create(dir).map_err(|e| {
        if e.kind() == std::io::ErrorKind::AlreadyExists {
            "replayed c_r".into()
        } else {
            io(e)
        }
    })?;
    sync(
        dir.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )
}
// Only the server binds a checked secret key. Its tag includes the entire preq.
fn pending_tag(pk: &[u8], sk: Option<&[u8]>, data: &[u8]) -> Res<[u8; 32]> {
    match sk {
        Some(sk) => server::slot_tag(sk, pk, data),
        None => Ok(hash(&[PENDING_DOMAIN, pk, data])),
    }
}
fn pending(dir: &Path, pk: &[u8], sk: Option<&[u8]>, data: &[u8]) -> Res<()> {
    let tag = pending_tag(pk, sk, data)?;
    let mut f = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(dir.join("pending"))
        .map_err(io)?;
    f.write_all(data)
        .and_then(|_| f.write_all(&tag))
        .and_then(|_| f.sync_all())
        .map_err(io)?;
    sync(dir)
}
fn load(dir: &Path, pk: &[u8], sk: Option<&[u8]>, n: usize) -> Res<Vec<u8>> {
    let mut data = Vec::new();
    if dir.join("used").exists() {
        return Err("replayed c_r".into());
    }
    match File::open(dir.join("pending")) {
        Ok(f) => {
            f.take((n + DIGEST_BYTES + 1) as u64)
                .read_to_end(&mut data)
                .map_err(io)?;
        }
        Err(_) if dir.join("used").exists() => return Err("replayed c_r".into()),
        Err(_) => return Err("unknown or unavailable slot".into()),
    }
    if data.len() != n + DIGEST_BYTES {
        return Err("invalid pending slot".into());
    }
    let tag = pending_tag(pk, sk, &data[..n])?;
    if tag
        .iter()
        .zip(&data[n..])
        .fold(0u8, |diff, (a, b)| diff | (a ^ b))
        != 0
    {
        return Err("invalid pending slot".into());
    }
    data.truncate(n);
    Ok(data)
}
fn mark_used(dir: &Path) -> Res<()> {
    // Linearization point for concurrent clients / servers. Fail closed on a crash.
    let mut f = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(dir.join("used"))
        .map_err(|e| {
            if e.kind() == std::io::ErrorKind::AlreadyExists {
                "replayed c_r".into()
            } else {
                io(e)
            }
        })?;
    f.write_all(b"consumed\n")
        .and_then(|_| f.sync_all())
        .map_err(io)?;
    sync(dir)
}
fn consume(dir: &Path) -> Res<()> {
    mark_used(dir)?;
    fs::remove_file(dir.join("pending")).map_err(io)?;
    sync(dir)
}
pub fn keygen(setup: &[u8; SETUP]) -> (Vec<u8>, Vec<u8>) {
    server::keygen_with_setup(setup)
}
// Exclude the full 128-coefficient mask interval. Its disclosure in preq
// would expose x by subtraction once the online message is public.
fn public_fragment(cr: &[u8], d0: &[u8]) -> Vec<u8> {
    [
        cr,
        &d0[..DX_HEAD_BYTES],
        &d0[DX_HEAD_BYTES + DX_INPUT_BYTES..],
    ]
    .concat()
}
/// No client input is available or needed here.
pub fn pre_client(setup: &[u8], pk: &[u8], dir: &Path) -> Res<Vec<u8>> {
    check_pk(setup, pk)?;
    let (cr, rar, prebits, d0) = lattice::preprocess(ck(pk));
    let st = [cr.as_slice(), &rar, &d0, &pack_lsb(&prebits)].concat();
    if st.len() != CLIENT_PRE {
        return Err("preprocessing layout".into());
    }
    create_slot(dir)?;
    pending(dir, pk, None, &st)?;
    Ok(public_fragment(&cr, &d0))
}
pub fn pre_server(setup: &[u8], pk: &[u8], sk: &[u8], ledger: &Path, preq: &[u8]) -> Res<Vec<u8>> {
    check_pk(setup, pk)?;
    canonical(preq, PREQ)?;
    let cr = &preq[..CR];
    let dir = ledger.join(hex(&index(pk, cr)));
    create_slot(&dir)?;
    let (v, e) = server::preprocess(sk, pk, cr)?;
    let st = [preq, &v, &pack_lsb(&e)].concat();
    if st.len() != SERVER_PRE {
        return Err("preprocessing layout".into());
    }
    pending(&dir, pk, Some(sk), &st)?;
    Ok(v)
}
fn state_binding(pk: &[u8], req: &[u8], state: &[u8]) -> [u8; 32] {
    hash(&[STATE_DOMAIN, pk, state, req])
}
pub fn request(
    setup: &[u8],
    pk: &[u8],
    dir: &Path,
    v: &[u8],
    x: &[u8; 16],
) -> Res<(Vec<u8>, Vec<u8>, Timings)> {
    check_pk(setup, pk)?;
    canonical(v, PREP)?;
    let now = Instant::now();
    let prev = load(dir, pk, None, CLIENT_PRE)?;
    let (cr, tail) = prev.split_at(CR);
    let (rar, tail) = tail.split_at(CX_BYTES);
    let (d0, packed) = tail.split_at(DX_BYTES);
    canonical(cr, CR)?;
    // In the joint layout this field is an unrestricted 128-bit pad.
    if !cfg!(feature = "joint-mask") {
        canonical(d0, DX_BYTES)?;
    }
    canonical(rar, CX_BYTES)?;
    let prebits: Vec<_> = bits(packed).collect();
    consume(dir)?;
    let (statement, witness) = prepare(x, ck(pk), cr, rar, &prebits, d0)?;
    let public = [pk, &statement].concat();
    let prepare_ms = ms(now);
    let (proof, mut tm) = prove_core(&public, Role::Client, &witness, Flow::Split)?;
    tm.prepare_ms = prepare_ms;
    let packet = [
        &index(pk, cr)[..],
        &statement[CK_BYTES..lattice::CR_START],
        &statement[DX_INPUT_START..DX_INPUT_END],
        &proof,
    ]
    .concat();
    let mut private = [
        x.as_slice(),
        &packed[..R_SIGN_BYTES],
        &public_fragment(cr, d0),
        v,
    ]
    .concat();
    private.extend(state_binding(pk, &packet, &private));
    Ok((packet, private, tm))
}
fn split(packet: &[u8], n: usize) -> Res<(&[u8], &[u8])> {
    if packet.len() <= n || packet.len() > MAX_PACKET {
        return Err("invalid wire length".into());
    }
    Ok(packet.split_at(n))
}
fn request_statement(pk: &[u8], preq: &[u8], raw: &[u8]) -> Res<Vec<u8>> {
    canonical(preq, PREQ)?;
    if raw.len() != RAW_REQUEST {
        return Err("invalid request size".into());
    }
    let (cr, public) = preq.split_at(CR);
    if raw[..DIGEST_BYTES] != index(pk, cr) {
        return Err("slot mismatch".into());
    }
    let (head, tail) = public.split_at(DX_HEAD_BYTES);
    let (cx, mid) = raw[DIGEST_BYTES..].split_at(CX_BYTES);
    // Restore the exact original statement for BOTH proof transcripts.
    Ok([&pk[..CK_BYTES], cx, cr, head, mid, tail].concat())
}
pub fn verify_request(setup: &[u8], pk: &[u8], preq: &[u8], req: &[u8]) -> Res<Timings> {
    check_pk(setup, pk)?;
    let (raw, proof) = split(req, RAW_REQUEST)?;
    let st = request_statement(pk, preq, raw)?;
    verify_core(&[pk, &st].concat(), Role::Client, proof, Flow::Split)
}

pub fn blind_eval(
    setup: &[u8],
    pk: &[u8],
    sk: &[u8],
    ledger: &Path,
    req: &[u8],
) -> Res<(Vec<u8>, Timings, Timings)> {
    check_pk(setup, pk)?;
    let (raw, proof1) = split(req, RAW_REQUEST)?;
    let dir = ledger.join(hex(&raw[..DIGEST_BYTES]));
    let prev = load(&dir, pk, Some(sk), SERVER_PRE)?;
    let (preq, tail) = prev.split_at(PREQ);
    let (v, noise) = tail.split_at(PREP);
    let request = request_statement(pk, preq, raw)?;
    let verified = verify_core(&[pk, &request].concat(), Role::Client, proof1, Flow::Split)?;
    consume(&dir)?;
    let now = Instant::now();
    let (packet, tm) = prove_response(
        pk,
        sk,
        &request,
        v,
        &bits(noise).collect::<Vec<_>>(),
        now,
        Flow::Split,
    )?;
    Ok((packet, verified, tm))
}

fn prove_response(
    pk: &[u8],
    sk: &[u8],
    request: &[u8],
    v: &[u8],
    noise: &[u8],
    now: Instant,
    flow: Flow,
) -> Res<(Vec<u8>, Timings)> {
    let (u, active) = server::respond_authenticated(sk, pk, request, noise)?;
    if active.len() != Role::Server.active() || active.iter().any(|&b| b > 1) {
        return Err("bad server witness".into());
    }
    let mut data = active.clone();
    data.extend(bits(&random(5)).take(36));
    let secret = Secret {
        trace: Vec::new(),
        data,
        active,
        pads: gkr::sample_pads(Role::Server),
    };
    let public = [pk, request, v, &u].concat();
    let prepare_ms = ms(now);
    let (proof, mut tm) = prove_core(&public, Role::Server, &secret, flow)?;
    tm.prepare_ms = prepare_ms;
    Ok(([&u[..], &proof].concat(), tm))
}
/// Use verify_request as well when checking a complete third-party transcript.
pub fn verify_response(
    setup: &[u8],
    pk: &[u8],
    preq: &[u8],
    v: &[u8],
    req: &[u8],
    resp: &[u8],
) -> Res<Timings> {
    check_pk(setup, pk)?;
    canonical(v, PREP)?;
    let (raw, _) = split(req, RAW_REQUEST)?;
    let (request, (u, proof)) = (
        request_statement(pk, preq, raw)?,
        split(resp, RAW_RESPONSE)?,
    );
    verify_core(
        &[pk, &request, v, u].concat(),
        Role::Server,
        proof,
        Flow::Split,
    )
}
pub fn finalize(
    setup: &[u8],
    pk: &[u8],
    state: &[u8],
    req: &[u8],
    resp: &[u8],
) -> Res<(Vec<u8>, Timings)> {
    check_pk(setup, pk)?;
    if req.len() > MAX_PACKET
        || state.len() != STATE
        || state_binding(pk, req, &state[..STATE - DIGEST_BYTES]) != state[STATE - DIGEST_BYTES..]
    {
        return Err("wrong local state or mismatched request".into());
    }
    let (preq, v) = state[STATE_PREFIX..STATE - DIGEST_BYTES].split_at(PREQ);
    let tm = verify_response(setup, pk, preq, v, req, resp)?;
    let r_signs: Vec<_> = bits(&state[INPUT_BYTES..STATE_PREFIX]).collect();
    let y = server::finalize(
        state[..INPUT_BYTES].try_into().unwrap(),
        pk,
        &r_signs,
        &[v, &resp[..RAW_RESPONSE]].concat(),
    )?;
    Ok((y, tm))
}
pub fn eval(setup: &[u8], pk: &[u8], sk: &[u8], x: &[u8; 16]) -> Res<Vec<u8>> {
    check_pk(setup, pk)?;
    if sk.len() != SK {
        return Err("wrong secret key size".into());
    }
    server::eval(x, pk, sk)
}
