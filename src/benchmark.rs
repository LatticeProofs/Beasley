//! Only verified trials reach stdout. Output timings are elapsed nanoseconds
//! and lengths are calculated from serialized messages, excluding framing.
use super::{packing, params::*, protocol::*, random, verify_core, Res, Role};
use std::time::Instant;

const HEADER:&str="preset,m,schedule,trial,request_ns,blindeval_ns,finalize_ns,prove1_ns,verify1_ns,lattice_ns,prove2_ns,verify2_ns,semi_blindeval_ns,eval_ns,setup_ns,keygen_ns,pi1_bytes,pi2_bytes,request_bytes,response_bytes,semi_response_bytes,verified,pk_bytes,raw_request_bytes,raw_response_bytes,semi_request_bytes,semi_pi1_bytes";

fn profile() -> Res<()> {
    for role in [Role::Client, Role::Server] {
        let (expected, config) = role.profile();
        let actual = crate::runtime::v2::witness_selection::witness_count(
            packing::setup(role)?.layout.witness_count,
        )?;
        if actual != expected {
            return Err(format!(
                "{role:?} witness has {actual} words, expected {expected}"
            ));
        }
        eprintln!(
            "{PRESET} m={M} {SCHEDULE} {role:?} n_w={actual} k={} s_p={} n_p={} t={}",
            config.k, config.s, config.n, config.t
        );
    }
    Ok(())
}

fn trial(number: usize, tests: bool) -> Res<()> {
    let now = Instant::now();
    let pp = setup();
    let tsu = now.elapsed().as_nanos();
    let now = Instant::now();
    let mut server = keygen(&pp);
    let tkg = now.elapsed().as_nanos();
    let pk = server.public_key().to_vec();
    let x: Input = random(16).try_into().unwrap();
    let mut cost = Costs::default();
    let now = Instant::now();
    let (state, req) = request(&pp, x, &mut cost)?;
    let tr = now.elapsed().as_nanos();
    let now = Instant::now();
    let reply = server.blind_eval(&pp, &req, true, &mut cost)?;
    let tb = now.elapsed().as_nanos();
    let now = Instant::now();
    let full = finalize(&pp, &pk, state, &req, &reply, true, &mut cost)?;
    let tf = now.elapsed().as_nanos();
    let now = Instant::now();
    let direct = server.eval(&x);
    let te = now.elapsed().as_nanos();
    // Independent masking of the same input. Reusing the first request
    // here would measure the replay path rather than a second evaluation.
    let mut other = Costs::default();
    let (state2, req2) = request(&pp, x, &mut other)?;
    let now = Instant::now();
    let bare = server.blind_eval(&pp, &req2, false, &mut other)?;
    let ts = now.elapsed().as_nanos();
    let semi = finalize(&pp, &pk, state2, &req2, &bare, false, &mut other)?;
    if full != direct || full != semi || bare.len() != RESP || pk.len() != PK {
        return Err(
            "Finalize, semi-honest Finalize and direct Eval disagree or sizes differ".into(),
        );
    }
    let duplicate = server.blind_eval(&pp, &req, true, &mut other);
    if duplicate.as_ref().err().map(String::as_str) != Some("repeated commitment") {
        return Err("repeated request did not trigger replay protection".into());
    }
    if tests {
        if server.eval(&x) != direct {
            return Err("Eval is not deterministic".into());
        }
        let mut bad = req.clone();
        *bad.last_mut().unwrap() ^= 1;
        let modified = server.blind_eval(&pp, &bad, true, &mut other);
        match modified {
            Err(e) if e != "repeated commitment" && e != "per-key cap reached" => {}
            _ => return Err("modified client proof did not fail verification".into()),
        }
        let restored = Setup::from_seed(pp.to_bytes());
        let vr = super::encoding::RequestMatrix::new(&req[..C1]);
        let matrices = Matrices {
            pp: &restored,
            vr: &vr,
        };
        let mut stmt = [
            pp.seed(Role::Server),
            &pk[..C2],
            &req[..REQ],
            &reply[..RESP],
        ]
        .concat();
        let mut modified = reply[RESP..].to_vec();
        *modified.last_mut().unwrap() ^= 1;
        verify_core(&stmt, Role::Server, &reply[RESP..], matrices)?;
        if verify_core(&stmt, Role::Server, &modified, matrices).is_ok() {
            return Err("modified server proof accepted".into());
        }
        stmt[32 + C2 + C1] ^= 1;
        if verify_core(&stmt, Role::Server, &reply[RESP..], matrices).is_ok() {
            return Err("changed statement accepted".into());
        }
        test_cap(&mut server, &pp, &req)?;
        eprintln!("PASS: verified both proofs, 32-byte outputs, replay rejection, cap and invalid messages");
    }
    if number > 0 {
        let times = [
            tr,
            tb,
            tf,
            cost.prove1,
            cost.verify1,
            cost.lattice,
            cost.prove2,
            cost.verify2,
            ts,
            te,
            tsu,
            tkg,
        ];
        let fields = times.map(|t| t.to_string()).join(",");
        println!(
            "{PRESET},{M},{SCHEDULE},{number},{fields},{},{},{},{},{},true,{},{},{},{},{}",
            req.len() - REQ,
            reply.len() - RESP,
            req.len(),
            reply.len(),
            bare.len(),
            pk.len(),
            REQ,
            bare.len(),
            req2.len(),
            req2.len() - REQ
        );
    }
    Ok(())
}

pub fn run(args: Vec<String>) -> Res<()> {
    profile()?;
    match args.as_slice() {
        [action] if action == "test" => trial(0, true),
        [action, w, n] if action == "run" => {
            let warmups = w.parse::<usize>().map_err(|_| "bad warm-up count")?;
            let samples = n.parse::<usize>().map_err(|_| "bad trial count")?;
            if samples == 0 {
                return Err("expected at least one sample".into());
            }
            println!("{HEADER}");
            for _ in 0..warmups {
                trial(0, false)?;
            }
            for i in 1..=samples {
                trial(i, false)?;
            }
            Ok(())
        }
        _ => Err("usage: beasley test | beasley run WARMUPS SAMPLES".into()),
    }
}
