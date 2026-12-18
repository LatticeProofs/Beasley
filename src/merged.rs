//! One request and one response. Both parties prepare the one-use values
//! during their calls, without a pending file or public matrix cache file.
//! Both proofs use the same relations as the split protocol but have a
//! different transcript domain. Replay prevention is shared across modes.
use super::*;

pub const RAW_REQUEST: usize = STATEMENT_BYTES - CK_BYTES; // C_x || c_r || d_x
pub const RAW_RESPONSE: usize = RESPONSE; // v || u
pub const STATE: usize = STATE_PREFIX + DIGEST_BYTES;

fn binding(pk: &[u8], req: &[u8], state: &[u8]) -> [u8; 32] {
    hash(&[b"BQFRS/merged-client-state/v1", DOMAIN, pk, state, req])
}

/// The input already exists when we generate R and both commitment openings.
/// Keep only x, packed signs of R and a binding to this exact outgoing request.
pub fn request(setup: &[u8], pk: &[u8], x: &[u8; 16]) -> Res<(Vec<u8>, Vec<u8>, Timings)> {
    check_pk(setup, pk)?;
    let now = Instant::now();
    let (cr, rar, signs, d0) = lattice::preprocess(ck(pk));
    let (statement, secret) = prepare(x, ck(pk), &cr, &rar, &signs, &d0)?;
    let public = [pk, &statement].concat();
    let prepare_ms = ms(now);
    let (proof, mut tm) = prove_core(&public, Role::Client, &secret, Flow::Merged)?;
    tm.prepare_ms = prepare_ms;
    let req = [&statement[CK_BYTES..], &proof].concat();
    let mut state = [x.as_slice(), &pack_lsb(&signs[..R_SIGN_BITS])].concat();
    state.extend(binding(pk, &req, &state));
    Ok((req, state, tm))
}

fn statement<'a>(pk: &[u8], req: &'a [u8]) -> Res<(Vec<u8>, &'a [u8])> {
    let (raw, proof) = split(req, RAW_REQUEST)?;
    let ring_len = lattice::RING_END - CK_BYTES;
    canonical(&raw[..ring_len], ring_len)?;
    Ok(([&pk[..CK_BYTES], raw].concat(), proof))
}

pub fn verify_request(setup: &[u8], pk: &[u8], req: &[u8]) -> Res<Timings> {
    check_pk(setup, pk)?;
    let (r, proof) = statement(pk, req)?;
    verify_core(&[pk, &r].concat(), Role::Client, proof, Flow::Merged)
}

pub fn blind_eval(
    setup: &[u8],
    pk: &[u8],
    sk: &[u8],
    ledger: &Path,
    req: &[u8],
) -> Res<(Vec<u8>, Timings, Timings)> {
    check_pk(setup, pk)?;
    let (r, proof) = statement(pk, req)?;
    let verified = verify_core(&[pk, &r].concat(), Role::Client, proof, Flow::Merged)?;
    let cr = &r[lattice::CR_START..lattice::DX_START];
    // Only a verified request can reserve a slot. A crash after reservation
    // can lose a slot, but an existing directory always prevents replay.
    let dir = ledger.join(hex(&index(pk, cr)));
    create_slot(&dir)?;
    mark_used(&dir)?;
    let now = Instant::now();
    let (v, noise) = server::preprocess(sk, pk, cr)?;
    // The same stack frame owns both the checked key and fresh errors.
    let (response, tm) = prove_response(pk, sk, &r, &v, &noise, now, Flow::Merged)?;
    Ok(([v, response].concat(), verified, tm))
}

fn verify_response(pk: &[u8], r: &[u8], resp: &[u8]) -> Res<Timings> {
    let (raw, proof) = split(resp, RAW_RESPONSE)?;
    canonical(raw, RAW_RESPONSE)?;
    verify_core(&[pk, r, raw].concat(), Role::Server, proof, Flow::Merged)
}

pub fn verify(setup: &[u8], pk: &[u8], req: &[u8], resp: &[u8]) -> Res<(Timings, Timings)> {
    check_pk(setup, pk)?;
    let (r, proof) = statement(pk, req)?;
    let a = verify_core(&[pk, &r].concat(), Role::Client, proof, Flow::Merged)?;
    let b = verify_response(pk, &r, resp)?;
    Ok((a, b))
}

pub fn finalize(
    setup: &[u8],
    pk: &[u8],
    state: &[u8],
    req: &[u8],
    resp: &[u8],
) -> Res<(Vec<u8>, Timings)> {
    check_pk(setup, pk)?;
    if state.len() != STATE
        || req.len() > MAX_PACKET
        || binding(pk, req, &state[..STATE - DIGEST_BYTES]) != state[STATE - DIGEST_BYTES..]
    {
        return Err("wrong local state or mismatched request".into());
    }
    let (r, _) = statement(pk, req)?;
    let checked = verify_response(pk, &r, resp)?;
    let signs = bits(&state[INPUT_BYTES..STATE_PREFIX]).collect::<Vec<_>>();
    let token = server::finalize(
        state[..INPUT_BYTES].try_into().unwrap(),
        pk,
        &signs,
        &resp[..RAW_RESPONSE],
    )?;
    Ok((token, checked))
}
