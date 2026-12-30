#!/usr/bin/env python3
"""Run Beasley on a single thread or check archived results with Python alone."""

import argparse
import csv
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

from paper_results import FIELDS, JOINT, ROWS, SEPARATE, TRIALS, read_samples, read_trials, reports

ROOT = Path(__file__).resolve().parents[1]
CONTROL = (5, SEPARATE)
CONFIGS = ROWS + [CONTROL]
WARMUPS = 3
MAC = sys.platform == "darwin" and platform.machine() == "arm64"
FLAGS = "-C target-cpu=native" + (" -C target-feature=+aes,+sha2,+neon" if MAC else "")
# Keep temporary proof buffers available between rounds on glibc.
# These apply only to the child measurement processes.
ALLOCATOR = {"MALLOC_MMAP_THRESHOLD_": str(32 << 20),
             "MALLOC_TRIM_THRESHOLD_": str(256 << 20)} if not MAC else {}


def sha256(file):
    with file.open("rb") as stream:
        h = hashlib.sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
        return h.hexdigest()


def source_hash():
    files = [ROOT / name for name in ("Cargo.toml", "Cargo.lock", "build.rs", "reproduce.sh",
                                       "rust-toolchain.toml", "scripts/prepare.sh",
                                       "scripts/runner.py", "scripts/paper_results.py")]
    files += list((ROOT / "tests").rglob("*.rs"))
    files += list((ROOT / "src").rglob("*.rs")) + list(ROOT.glob("*.patch"))
    h = hashlib.sha256()
    for path in sorted(files):
        if path.is_file():
            h.update((path.relative_to(ROOT).as_posix() + " " + sha256(path) + "\n").encode())
    return h.hexdigest()


def features(key):
    m, schedule = key
    return f"m{m}" + (",aligned" if schedule == JOINT else "")


def environment(cpu):
    if MAC:
        # Read the public model name only. No hardware identifiers are saved.
        details = subprocess.check_output(["/usr/sbin/system_profiler", "SPHardwareDataType"], text=True)
        chip = re.search(r"Apple M[0-9]+(?: (?:Max|Pro|Ultra))?", details)
        model = chip.group() if chip else "Apple Silicon"
        cfg = subprocess.check_output(["rustc", "--print", "cfg", *FLAGS.split()], text=True)
        cpu_features = sorted(re.findall(r'target_feature="(aes|neon|sha2|sha3)"', cfg))
        if not {"aes", "neon", "sha2"}.issubset(cpu_features):
            raise ValueError("the AArch64 build needs NEON, PMULL and SHA2")
    else:
        info = {}
        for block in Path("/proc/cpuinfo").read_text().split("\n\n"):
            entry = {k.strip(): v.strip() for k, v in
                     (line.split(":", 1) for line in block.splitlines() if ":" in line)}
            if entry.get("processor") == str(cpu):
                info = entry
                break
        flags = set(info.get("flags", "").split())
        relevant = {"avx", "avx2", "pclmulqdq", "vpclmulqdq", "sha_ni", "gfni", "aes", "vaes", "bmi2"}
        relevant.update(f for f in flags if f.startswith("avx512"))
        model = info.get("model name", "unknown")
        cpu_features = sorted(flags & relevant)
    data = {
        "os": "macOS" if MAC else "Linux",
        "os_version": platform.mac_ver()[0] if MAC else platform.release().split("-")[0],
        "affinity": "OS scheduled" if MAC else "pinned",
        "kernel": platform.release().split("-")[0],
        "architecture": platform.machine(),
        "cpu": cpu,
        "processor": model,
        "cpu_features": cpu_features,
        "rustflags": FLAGS,
        "rayon_threads": 1,
        "allocator_env": ALLOCATOR,
        "libc": " ".join(platform.libc_ver()),
        "source_sha256": source_hash(),
    }
    for tool in ("rustc", "cargo"):
        version = subprocess.check_output([tool, "--version"], cwd=ROOT, text=True)
        data[tool] = version.strip().split()[1]
    for project, key in ((ROOT, "git_commit"), (ROOT / "upstream", "longfellow_commit")):
        if (project / ".git").exists() and shutil.which("git"):
            git = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=project,
                                 capture_output=True, text=True)
            if git.returncode == 0 and re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", git.stdout.strip()):
                data[key] = git.stdout.strip()
    return data


def build(configs, env, temporary):
    target = temporary.parent / "release" / "beasley"
    binaries = {}
    for key in configs:
        name = features(key)
        print(f"Building {name}", flush=True)
        subprocess.run(["cargo", "build", "--release", "--locked", "--bin", "beasley",
                        "--features", name], cwd=ROOT, env=env, check=True)
        # Cargo reuses the output name when the selected features change.
        binaries[key] = temporary / name
        shutil.copy2(target, binaries[key])
    return binaries


def write_trials(path, rows):
    with path.open("x", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows({f: row[f] for f in FIELDS} for row in rows)


def check(out):
    manifest = json.loads((out / "environment.json").read_text())
    if manifest["source_sha256"] != source_hash():
        raise ValueError("source digest differs from the measured revision")
    if (manifest["mode"], manifest["warmups"], manifest["trials"]) != ("full", WARMUPS, TRIALS):
        raise ValueError("expected a complete benchmark run")
    if set(manifest["binary_sha256"]) != {features(key) for key in CONFIGS}:
        raise ValueError("missing build configuration")
    with (out / "extra.csv").open(newline="", encoding="utf-8") as stream:
        read_trials(stream, [CONTROL], TRIALS)
    tables = reports(read_samples(out / "samples.csv"))
    files = ["samples.csv", "extra.csv"]
    for name, text in tables.items():
        path = "report/" + name
        if (out / path).read_bytes() != text.encode():
            raise ValueError(f"{path} differs from the recomputed results")
        files.append(path)
    if {f: sha256(out / f) for f in files} != manifest["files_sha256"]:
        raise ValueError("archived file checksums differ")
    print(f"Verified {len(ROWS)*TRIALS} paper trials, {TRIALS} control trials and {len(tables)} reports.")
    print(f"Read {out / 'report/summary.md'}")


def run(mode, out, cpu):
    if MAC:
        if cpu is not None:
            raise ValueError("--cpu is Linux only. On macOS omit it for a single OS-scheduled thread.")
        allowed = None
    elif sys.platform == "linux" and platform.machine() == "x86_64":
        allowed = os.sched_getaffinity(0)
        if cpu is None:
            cpu = min(allowed)
        if cpu not in allowed:
            raise ValueError(f"logical CPU {cpu} is unavailable. Allowed CPUs: {sorted(allowed)}")
    else:
        raise ValueError("use Linux x86-64 or macOS arm64 for timing, or check saved data offline")
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"choose a new or empty output directory. Refusing to overwrite {out}")
    out.mkdir(parents=True, exist_ok=True)
    scheduling = "OS-scheduled thread" if MAC else f"logical CPU {cpu}"
    print(f"Mode {mode}, {scheduling}, output {out}", flush=True)
    configs = [ROWS[0]] if mode == "smoke" else CONFIGS
    warmups, trials = {"smoke": (0, 1), "full": (WARMUPS, TRIALS), "test": (0, 0)}[mode]
    env = dict(os.environ, RUSTFLAGS=FLAGS, RAYON_NUM_THREADS="1")
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    target = Path(env.get("CARGO_TARGET_DIR", ROOT / "target")).resolve()
    env["CARGO_TARGET_DIR"] = str(target)
    subprocess.run(["bash", "scripts/prepare.sh"], cwd=ROOT, check=True, env=env)
    meta = environment(cpu)
    meta.update(mode=mode, warmups=warmups, trials=trials)
    target.mkdir(parents=True, exist_ok=True)
    main_rows, control_rows = [], []
    with tempfile.TemporaryDirectory(prefix="beasley-", dir=target) as tmp:
        binaries = build(configs, env, Path(tmp))
        if mode == "test":
            for key in configs:
                subprocess.run(["cargo", "test", "--locked", "--release", "--tests",
                                "--features", features(key)], cwd=ROOT, env=env, check=True)
        meta["binary_sha256"] = {features(key): sha256(path) for key, path in binaries.items()}
        # Pin only the protocol runs. No build or network access in the measured loop.
        env.update(ALLOCATOR)
        if allowed is not None:
            os.sched_setaffinity(0, {cpu})
        try:
            if allowed is not None and os.sched_getaffinity(0) != {cpu}:
                raise RuntimeError("could not pin the measurement process")
            for key, binary in binaries.items():
                print(f"Running m={key[0]} {key[1]}", flush=True)
                if mode == "test":
                    subprocess.run([binary, "test"], cwd=ROOT, env=env, check=True)
                    continue
                output = subprocess.check_output([binary, "run", str(warmups), str(trials)],
                                                 cwd=ROOT, env=env, text=True)
                rows = read_trials(io.StringIO(output), [key], trials)[key]
                destination = control_rows if key == CONTROL else main_rows
                destination.extend(rows[i] for i in range(1, trials + 1))
        finally:
            if allowed is not None:
                os.sched_setaffinity(0, allowed)
    files = []
    if mode != "test":
        write_trials(out / "samples.csv", main_rows)
        files.append("samples.csv")
    if mode == "full":
        write_trials(out / "extra.csv", control_rows)
        files.append("extra.csv")
        (out / "report").mkdir()
        for name, text in reports(read_samples(out / "samples.csv")).items():
            path = "report/" + name
            (out / path).write_bytes(text.encode())
            files.append(path)
    meta["files_sha256"] = {f: sha256(out / f) for f in files}
    (out / "environment.json").write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n")
    if mode == "full":
        check(out)
    elif mode == "smoke":
        print("Verified one B2-256 rank-5 JointAligned trial.")
    else:
        print(f"Passed protocol self-tests for all {len(configs)} configurations.")


def main():
    parser = argparse.ArgumentParser(prog="bash reproduce.sh", description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""Examples
  bash reproduce.sh check                   Recompute the reports in results/ offline
  bash reproduce.sh smoke                   Build and verify one rank-5 trial
  bash reproduce.sh test                    Run all seven protocol self-tests
  bash reproduce.sh full --out runs/paper   Run 3 warm-ups and 10 trials per profile
  bash reproduce.sh check --out runs/paper  Check the new measurements""")
    parser.add_argument("mode", choices=("smoke", "full", "check", "test"),
                        help="one trial, all measurements, offline report check, or protocol self-tests")
    parser.add_argument("--out", type=Path, help="write a new run here or check an existing full run")
    parser.add_argument("--cpu", type=int, help="Linux logical CPU to pin (default: first allowed CPU)")
    if len(sys.argv) == 1:
        parser.print_help()
        return
    args = parser.parse_args()
    try:
        if args.mode == "check":
            check(args.out or ROOT / "results")
            if args.out is None:
                check(ROOT / "results" / "macos")
        else:
            stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
            run(args.mode, args.out or ROOT / "runs" / f"{args.mode}-{stamp}", args.cpu)
    except (OSError, ValueError, RuntimeError, KeyError, TypeError, csv.Error, subprocess.CalledProcessError) as exc:
        sys.exit(f"Beasley {args.mode} failed: {exc}")


if __name__ == "__main__":
    main()
