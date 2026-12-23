//! Setup-time proof that c_k and the binding rows use the same signed k.
//! Only validated public bytes are cached. Rotating either file forces a
//! full check. Every entry point rechecks the caller's authenticated setup.
use super::*;
use std::cell::RefCell;

thread_local! {
    static VERIFIED: RefCell<(Vec<u8>,Vec<u8>)> = const {RefCell::new((Vec::new(), Vec::new()))};
}

pub(super) fn validated(pk: &[u8]) -> bool {
    VERIFIED.with_borrow(|(known, _)| known == pk)
}

/// Generate a standalone certificate from a freshly generated key pair.
pub fn certify_key(setup: &[u8], pk: &[u8], sk: &[u8]) -> Res<(Vec<u8>, Timings)> {
    let start = Instant::now();
    check_encoding(setup, pk)?;
    let active = server::key_witness(pk, sk)?;
    let role = Role::Key;
    if active.len() != role.active() || active.iter().any(|&b| b > 1) {
        return Err("invalid certificate witness".into());
    }
    let mut data = active.clone();
    let count = role.bits() - role.active();
    data.extend(bits(&random(count.div_ceil(8))).take(count));
    let secret = Secret {
        active,
        data,
        trace: Vec::new(),
        pads: gkr::sample_pads(role),
    };
    let prepare = ms(start);
    let (proof, mut tm) = prove_core(pk, role, &secret, Flow::KeyCertificate)?;
    tm.prepare_ms = prepare;
    Ok((proof, tm))
}

/// Validate the sidecar before using the key in this thread. A cache hit
/// returns None. No trust decision is persisted or inferred from a filename.
pub fn validate_key(setup: &[u8], pk: &[u8], proof: &[u8]) -> Res<Option<Timings>> {
    check_encoding(setup, pk)?;
    if proof.is_empty() || proof.len() > MAX_PACKET {
        return Err("invalid key certificate length".into());
    }
    if VERIFIED.with_borrow(|(known, cert)| known == pk && cert == proof) {
        return Ok(None);
    }
    let tm = verify_core(pk, Role::Key, proof, Flow::KeyCertificate)?;
    VERIFIED.set((pk.to_vec(), proof.to_vec()));
    Ok(Some(tm))
}
