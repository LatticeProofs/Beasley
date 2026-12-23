//! One key per profile. Two resident roles on the same logical CPU.
//! Each request uses new randomness. The issuer keeps a durable slot ledger.
//! The controller passes only the request and response between roles.
use longfellow_zk::qfrs::{self as q, voprf as v, Timings};
use std::{env, fs, path::Path, sync::mpsc::sync_channel, time::Instant};
use v::merged as m;

fn proof(t: &Timings) -> f64 {
    t.commit_ms + t.project_ms + t.keccak_ms + t.tree_ms + t.backend_ms
}

fn confirm_cpu(cpu: &str) {
    let status = fs::read_to_string("/proc/thread-self/status").unwrap();
    let actual = status
        .lines()
        .find_map(|s| s.strip_prefix("Cpus_allowed_list:"))
        .unwrap()
        .trim();
    assert_eq!(actual, cpu);
    cpu.parse::<usize>().expect("one logical CPU");
}

fn load_key(_s: &[u8], _pk: &[u8], _cert: &[u8]) {
    #[cfg(feature = "binding-rows")]
    {
        assert!(v::validate_key(_s, _pk, _cert).unwrap().is_some());
        assert!(v::validate_key(_s, _pk, _cert).unwrap().is_none());
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(
        args.len(),
        5,
        "expected CPU, new ledger directory, samples, warmups"
    );
    let cpu = &args[1];
    confirm_cpu(cpu);
    let ledger = Path::new(&args[2]);
    fs::create_dir(ledger).unwrap();
    let samples = args[3].parse::<usize>().unwrap();
    let warmup = args[4].parse::<usize>().unwrap();
    let s: [u8; v::SETUP] = q::random(v::SETUP).try_into().unwrap();
    let (pk, sk) = v::keygen(&s);
    #[cfg(feature = "binding-rows")]
    let cert = v::certify_key(&s, &pk, &sk).unwrap().0;
    #[cfg(not(feature = "binding-rows"))]
    let cert: Vec<u8> = Vec::new();
    let (request_tx, request_rx) = sync_channel::<Vec<u8>>(0);
    let (reply_tx, reply_rx) = sync_channel(0);
    let (ready_tx, ready_rx) = sync_channel(0);
    // The setup and public key are validated independently in each thread.
    std::thread::scope(|scope| {
        let (public, secret, certificate) = (&pk, &sk, &cert);
        scope.spawn(move || {
            confirm_cpu(cpu);
            load_key(&s, public, certificate);
            ready_tx.send(()).unwrap();
            for req in request_rx {
                let (reply, v1, p2) = m::blind_eval(&s, public, secret, ledger, &req).unwrap();
                reply_tx.send((reply, v1, p2)).unwrap();
            }
        });
        load_key(&s, &pk, &cert);
        ready_rx.recv().unwrap();
        println!("trial,cpu,pk_with_cert_B,request_B,reply_B,pi1_B,pi2_B,p1_ms,v1_ms,p2_ms,v2_ms,request_ms,issuer_roundtrip_ms,finalize_ms,total_ms");
        for i in 0..samples + warmup {
            let x: [u8; 16] = q::random(16).try_into().unwrap();
            let a = Instant::now();
            let (req, state, p1) = m::request(&s, &pk, &x).unwrap();
            let b = Instant::now();
            request_tx.send(req.clone()).unwrap();
            let (reply, v1, p2) = reply_rx.recv().unwrap();
            let c = Instant::now();
            let (token, v2) = m::finalize(&s, &pk, &state, &req, &reply).unwrap();
            let d = Instant::now();
            // Independent controls outside the measured path. Eval is a local
            // reference check. The issuer's request handler never sees x.
            assert_eq!(token, v::eval(&s, &pk, &sk, &x).unwrap());
            m::verify(&s, &pk, &req, &reply).unwrap();
            if i >= warmup {
                let ms = |t: std::time::Duration| t.as_secs_f64() * 1e3;
                println!(
                    "{},{},{},{},{},{},{},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6},{:.6}",
                    i + 1 - warmup,
                    cpu,
                    pk.len() + cert.len(),
                    req.len(),
                    reply.len(),
                    req.len() - m::RAW_REQUEST,
                    reply.len() - m::RAW_RESPONSE,
                    proof(&p1),
                    proof(&v1),
                    proof(&p2),
                    proof(&v2),
                    ms(b - a),
                    ms(c - b),
                    ms(d - c),
                    ms(d - a)
                );
            }
        }
        drop(request_tx);
    });
}
