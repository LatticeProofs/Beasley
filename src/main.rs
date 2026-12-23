//! Separate invocations for the client, server, and public verifier.
use longfellow_zk::qfrs::{self as q, voprf as v, Timings};
use std::{
    env,
    fs::{self, DirBuilder, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::Path,
    time::Instant,
};
use v::merged as m;
type R<T> = Result<T, String>;
const HELP: &str = r#"beasley-qfrs (research prototype)
  setup SETUP
  keygen SETUP SERVER_DIR
  verify-key SETUP PK   (binding-rows only; reads PK.cert)
  [--public-file LOCAL] pre-client SETUP PK CLIENT_DIR PREQ
  [--public-file LOCAL] pre-server SETUP SERVER_DIR PREQ PREP
  [--public-file LOCAL] request SETUP PK CLIENT_DIR PREP INPUT STATE REQUEST
  verify-request SETUP PK PREQ REQUEST
  [--public-file LOCAL] blind-eval SETUP SERVER_DIR REQUEST RESPONSE
  verify SETUP PK PREQ PREP REQUEST RESPONSE
  [--public-file LOCAL] finalize SETUP PK STATE REQUEST RESPONSE OUTPUT
  merged-request SETUP PK INPUT STATE REQUEST
  merged-blind-eval SETUP SERVER_DIR REQUEST RESPONSE
  merged-finalize SETUP PK STATE REQUEST RESPONSE OUTPUT
  merged-verify-request SETUP PK REQUEST
  merged-verify SETUP PK REQUEST RESPONSE
  eval SETUP SERVER_DIR INPUT OUTPUT
INPUT contains exactly 16 raw bytes. Use private paths for STATE, INPUT and OUTPUT.
Use new output files. keygen creates SERVER_DIR. Reuse it for all operations with that key.
pre-client creates a fresh CLIENT_DIR for each slot. Keep both directories private."#;
fn read(path: impl AsRef<Path>, limit: usize) -> R<Vec<u8>> {
    let mut b = Vec::new();
    File::open(path)
        .and_then(|f| f.take(1 + limit as u64).read_to_end(&mut b))
        .map_err(|e| e.to_string())?;
    if b.len() > limit {
        return Err("oversized input".into());
    }
    Ok(b)
}
fn fixed<const N: usize>(path: impl AsRef<Path>) -> R<[u8; N]> {
    read(path, N)?
        .try_into()
        .map_err(|_| format!("expected {N} bytes"))
}
fn save(path: impl AsRef<Path>, data: &[u8]) -> R<()> {
    let mut f = OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .map_err(|e| e.to_string())?;
    f.write_all(data)
        .and_then(|_| f.sync_all())
        .map_err(|e| e.to_string())
}
#[cfg(feature = "binding-rows")]
fn certificate_path(pk: &Path) -> std::path::PathBuf {
    let mut path = pk.as_os_str().to_os_string();
    path.push(".cert");
    path.into()
}

fn public_key(_setup: &[u8], path: impl AsRef<Path>) -> R<Vec<u8>> {
    let pk = read(path.as_ref(), q::PK)?;
    #[cfg(feature = "binding-rows")]
    {
        let cert = read(certificate_path(path.as_ref()), v::MAX_PACKET)?;
        let start = Instant::now();
        if let Some(t) = v::validate_key(_setup, &pk, &cert)? {
            let total = start.elapsed().as_secs_f64() * 1e3;
            stat("validate_certificate", &t);
            println!("verify_key total_ms={total:.6}");
        }
    }
    Ok(pk)
}
fn packet(path: &str) -> R<Vec<u8>> {
    read(path, v::MAX_PACKET)
}
fn stat(label: &str, x: &Timings) {
    println!(
        "{label} prepare_ms={:.3} commit_ms={:.3} project_ms={:.3} keccak_ms={:.3} tree_ms={:.3} backend_ms={:.3}",
        x.prepare_ms, x.commit_ms, x.project_ms, x.keccak_ms, x.tree_ms, x.backend_ms
    );
}

// The client needs its private state to finalize. Persist it before
// writing the outgoing request in either protocol mode.
fn save_request(
    state_path: &str,
    request_path: &str,
    raw_bytes: usize,
    (request, state, proof): (Vec<u8>, Vec<u8>, Timings),
) -> R<()> {
    save(state_path, &state)?;
    save(request_path, &request)?;
    stat("prove1", &proof);
    println!(
        "request_bytes={} nizk1_bytes={}",
        request.len(),
        request.len() - raw_bytes
    );
    Ok(())
}

fn save_response(
    path: &str,
    raw_bytes: usize,
    (response, verification, proof): (Vec<u8>, Timings, Timings),
) -> R<()> {
    save(path, &response)?;
    stat("verify1", &verification);
    stat("prove2", &proof);
    println!(
        "response_bytes={} nizk2_bytes={}",
        response.len(),
        response.len() - raw_bytes
    );
    Ok(())
}

fn run(a: &[String]) -> R<()> {
    if a.is_empty() || matches!(a[0].as_str(), "help" | "--help" | "-h") {
        println!("{HELP}");
        return Ok(());
    }
    if a.len() < 2 {
        return Err(HELP.into());
    }
    let start = Instant::now();
    let cmd = a[0].as_str();
    if cmd == "setup" && a.len() == 2 {
        return save(&a[1], &q::random(v::SETUP));
    }
    let setup = fixed::<{ v::SETUP }>(&a[1])?;
    match (cmd, &a[2..]) {
        ("keygen", [dir]) => {
            let (p, s) = v::keygen(&setup);
            let d = Path::new(dir);
            DirBuilder::new()
                .mode(0o700)
                .create(d)
                .map_err(|e| e.to_string())?;
            fs::create_dir(d.join("slots")).map_err(|e| e.to_string())?;
            #[cfg(feature = "binding-rows")]
            {
                let start = Instant::now();
                let (proof, t) = v::certify_key(&setup, &p, &s)?;
                let total = start.elapsed().as_secs_f64() * 1e3;
                stat("create_certificate", &t);
                println!("prove_key total_ms={total:.6}");
                save(d.join("public.bin.cert"), &proof)?;
            }
            save(d.join("secret.bin"), &s)?;
            save(d.join("public.bin"), &p)?;
        }
        #[cfg(feature = "binding-rows")]
        ("verify-key", [pk]) => {
            public_key(&setup, pk)?;
        }
        ("pre-client", [pk, client, preq]) => {
            let offline_request =
                v::pre_client(&setup, &public_key(&setup, pk)?, Path::new(client))?;
            save(preq, &offline_request)?;
            println!("preq_bytes={}", offline_request.len());
        }
        ("pre-server", [dir, preq, prep]) => {
            let d = Path::new(dir);
            let offline_response = v::pre_server(
                &setup,
                &public_key(&setup, d.join("public.bin"))?,
                &read(d.join("secret.bin"), q::SK)?,
                &d.join("slots"),
                &packet(preq)?,
            )?;
            save(prep, &offline_response)?;
            println!("prep_bytes={}", offline_response.len());
        }
        ("request", [pk, client, prep, x, state, req]) => {
            let outgoing = v::request(
                &setup,
                &public_key(&setup, pk)?,
                Path::new(client),
                &packet(prep)?,
                &fixed(x)?,
            )?;
            save_request(state, req, v::RAW_REQUEST, outgoing)?;
        }
        ("verify-request", [pk, preq, req]) => {
            let t = v::verify_request(
                &setup,
                &public_key(&setup, pk)?,
                &packet(preq)?,
                &packet(req)?,
            )?;
            stat("verify1", &t);
        }
        ("blind-eval", [dir, req, resp]) => {
            let d = Path::new(dir);
            let outgoing = v::blind_eval(
                &setup,
                &public_key(&setup, d.join("public.bin"))?,
                &read(d.join("secret.bin"), q::SK)?,
                &d.join("slots"),
                &packet(req)?,
            )?;
            save_response(resp, v::RAW_RESPONSE, outgoing)?;
        }
        ("verify", [pk, preq, prep, req, resp]) => {
            let k = public_key(&setup, pk)?;
            let r = packet(req)?;
            let preq = packet(preq)?;
            stat("verify1", &v::verify_request(&setup, &k, &preq, &r)?);
            stat(
                "verify2",
                &v::verify_response(&setup, &k, &preq, &packet(prep)?, &r, &packet(resp)?)?,
            );
        }
        ("finalize", [pk, state, req, resp, out]) => {
            let (y, t) = v::finalize(
                &setup,
                &public_key(&setup, pk)?,
                &read(state, v::STATE)?,
                &packet(req)?,
                &packet(resp)?,
            )?;
            save(out, &y)?;
            stat("verify2", &t);
        }
        ("merged-request", [pk, x, state, req]) => {
            let outgoing = m::request(&setup, &public_key(&setup, pk)?, &fixed(x)?)?;
            save_request(state, req, m::RAW_REQUEST, outgoing)?;
        }
        ("merged-blind-eval", [dir, req, resp]) => {
            let d = Path::new(dir);
            let outgoing = m::blind_eval(
                &setup,
                &public_key(&setup, d.join("public.bin"))?,
                &read(d.join("secret.bin"), q::SK)?,
                &d.join("slots"),
                &packet(req)?,
            )?;
            save_response(resp, m::RAW_RESPONSE, outgoing)?;
        }
        ("merged-verify-request", [pk, req]) => {
            stat(
                "verify1",
                &m::verify_request(&setup, &public_key(&setup, pk)?, &packet(req)?)?,
            );
        }
        ("merged-verify", [pk, req, resp]) => {
            let (a, b) = m::verify(
                &setup,
                &public_key(&setup, pk)?,
                &packet(req)?,
                &packet(resp)?,
            )?;
            stat("verify1", &a);
            stat("verify2", &b);
        }
        ("merged-finalize", [pk, state, req, resp, out]) => {
            let (y, t) = m::finalize(
                &setup,
                &public_key(&setup, pk)?,
                &read(state, m::STATE)?,
                &packet(req)?,
                &packet(resp)?,
            )?;
            save(out, &y)?;
            stat("verify2", &t);
        }
        ("eval", [dir, x, out]) => {
            let d = Path::new(dir);
            let y = v::eval(
                &setup,
                &public_key(&setup, d.join("public.bin"))?,
                &read(d.join("secret.bin"), q::SK)?,
                &fixed(x)?,
            )?;
            save(out, &y)?;
        }
        _ => return Err(HELP.into()),
    }
    println!(
        "accepted command={cmd} elapsed_ms={:.3}",
        start.elapsed().as_secs_f64() * 1e3
    );
    Ok(())
}
// Trusted local controller only. One short-lived worker per participant
// and slot. The command names and order are fixed. Reuse the ordinary
// file commands including all validation, replay checks and durable writes.
fn worker(role: &str) -> R<()> {
    use std::io::BufRead;
    let schedule: &[&str] = match role {
        "client" => &["pre-client", "request", "finalize"],
        "server" => &["pre-server", "blind-eval"],
        "merged-client" => &["merged-request", "merged-finalize"],
        "merged-server" => &["merged-blind-eval"],
        _ => return Err("expected client, server, merged-client or merged-server".into()),
    };
    let mut lines = std::io::stdin().lock().lines();
    for (i, &name) in schedule.iter().enumerate() {
        let line = lines
            .next()
            .ok_or("worker input ended early")?
            .map_err(|e| e.to_string())?;
        let args: Vec<_> = line.split('\t').map(str::to_owned).collect();
        if args.len() < 2 || args[0] != name {
            return Err(format!("expected {name}"));
        }
        if i == 0 && !role.starts_with("merged-") {
            q::prewarm(&fixed(&args[1])?)?;
        }
        run(&args)?;
        println!("DONE");
        std::io::stdout().flush().map_err(|e| e.to_string())?;
    }
    if lines.next().is_some() {
        return Err("extra worker command".into());
    }
    Ok(())
}

fn with_public_file(path: &Path, args: &[String]) -> R<()> {
    match args.first().map(String::as_str) {
        Some("pre-client" | "pre-server") => {
            run(args)?;
            let preq = if args[0] == "pre-client" { 4 } else { 3 };
            let packet = fixed::<{ v::PREQ }>(&args[preq])?;
            q::save_public(path, &fixed(&args[1])?, &packet[..v::CR])
        }
        Some("request" | "blind-eval" | "finalize") => {
            q::load_public(path)?;
            run(args)
        }
        _ => Err("public file requires a local slot command".into()),
    }
}
fn main() {
    // The benchmark independently pins the parent and requires an exact
    // singleton CPU mask in each fresh process, including both workers.
    if let Ok(expected) = env::var("QFRS_EXPECT_CPU") {
        let status = fs::read_to_string("/proc/self/status").expect("Linux CPU affinity");
        let actual = status
            .lines()
            .find_map(|s| s.strip_prefix("Cpus_allowed_list:"))
            .expect("processor list")
            .trim();
        assert_eq!(actual, expected);
        assert!(actual.parse::<usize>().is_ok());
        println!("affinity cpu_id={actual}");
    }
    let args: Vec<_> = env::args().skip(1).collect();
    let result = if args.len() >= 3 && args[0] == "--public-file" {
        with_public_file(Path::new(&args[1]), &args[2..])
    } else if args.len() == 2 && args[0] == "worker" {
        worker(&args[1])
    } else {
        run(&args)
    };
    if let Err(e) = result {
        eprintln!("rejected: {e}");
        std::process::exit(1)
    }
}
