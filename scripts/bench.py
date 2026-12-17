#!/usr/bin/env python3
"""Measure the Rust CLI with a fresh key, slot and input in every trial.

Use run.sh to select the binary and mapping. Only environment metadata,
timings and byte counts are saved. Both verification controls run separately.
"""

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import re
import statistics
import subprocess
import tempfile
import time
from contextlib import ExitStack
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PUBLIC_KEY = "server/public.bin"
ROLES = {
    "pre-client": "client",
    "pre-server": "server",
    "request": "client",
    "blind-eval": "server",
    "finalize": "client",
}
ONLINE_STAGES = ("request", "blind-eval", "finalize")
PUBLIC_READ_BYTES = {
    "request": 3_547_232,
    "blind-eval": 4_776_064,
    "finalize": 1_433_664,
}

# Independent accounting for src/wire.rs. The tuples give transmitted rows
# (two rows are reconstructed) and frontend elements including the carry.
MAGIC = b"BQFRS002"
RING_BYTES = 512 * 8
FIELD_BYTES = 16
DIGEST_BYTES = 32
K, S, QUERIES = 349, 12, 84
CLIENT_LAYOUT = {"shake96": (20, 1447), "mds": (16, 1406)}
SERVER_LAYOUT = (6, 358)
PREQ_BYTES = 31 * RING_BYTES - 1024
PREP_BYTES = 10 * RING_BYTES


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=30)
    parser.add_argument("--warmup", type=int, default=3)
    parser.add_argument("--cpu", type=int, default=20)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument(
        "--cold", action="store_true",
        help="start a process per command and use offline matrix files in split mode",
    )
    parser.add_argument(
        "--merged", action="store_true",
        help="one request and one reply, including all preprocessing online",
    )
    args = parser.parse_args()
    if args.samples < 1 or args.warmup < 0:
        parser.error("samples must be positive and warmup must be nonnegative")
    return args


def pin_cpu(cpu):
    os.sched_setaffinity(0, {cpu})
    if os.sched_getaffinity(0) != {cpu}:
        raise RuntimeError("must run on exactly one CPU")
    os.environ["QFRS_EXPECT_CPU"] = str(cpu)


def command_output(*cmd):
    return subprocess.check_output(cmd, text=True).strip()


def source_paths():
    """Include all patched Longfellow files as well as the local sources."""
    files = (
        "Cargo.lock",
        "Cargo.toml",
        "run.sh",
        "longfellow.patch",
        "upstream/rust/src/runtime/algebra/packing.rs",
        "upstream/rust/src/runtime/v2/dual_packing/generic.rs",
        "upstream/rust/src/runtime/v2/dual_packing/prover.rs",
        "upstream/rust/src/lib.rs",
        "upstream/rust/src/runtime/v2/zk.rs",
        "scripts/bench.py",
    )
    sources = set(Path("src").glob("*.rs"))
    sources.update(map(Path, files))
    changed = command_output("git", "-C", "upstream", "diff", "--name-only", "HEAD")
    sources.update(Path("upstream") / name for name in changed.splitlines())
    return sorted(sources)


def hashes(sources, binary):
    def sha256(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    result = {str(path): sha256(path) for path in sources}
    result["beasley-qfrs"] = sha256(binary)
    return result


def environment(args, mapping, sources, binary):
    allocator = ("MALLOC_MMAP_THRESHOLD_", "MALLOC_TRIM_THRESHOLD_", "GLIBC_TUNABLES")
    return {
        "protocol": "merged" if args.merged else "split",
        "wire": MAGIC.decode("ascii"),
        "affinity": sorted(os.sched_getaffinity(0)),
        "mapping": mapping,
        "mode": "cold" if args.cold else "resident",
        "utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "arch": platform.machine(),
        "uname": platform.release(),
        "cpu": args.cpu,
        "rustc": command_output("rustc", "-Vv"),
        "openssl": command_output("openssl", "version"),
        "flags": os.environ.get("RUSTFLAGS"),
        "allocator": {key: os.environ.get(key) for key in allocator},
        "longfellow": command_output("git", "-C", "upstream", "rev-parse", "HEAD"),
        "model": next(
            line.split(":", 1)[-1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        "profile": "release",
        "rss": (
            "Linux wait4 ru_maxrss for fresh processes. Resident stages use "
            "cumulative per-process VmHWM and CPU deltas from Linux schedstat."
        ),
        "warmup": args.warmup,
        "samples": args.samples,
        "sha256": hashes(sources, binary),
    }


def breakdown(data, role, mapping, merged):
    """Split one verified packet into payload, frontend proof and PCS bytes."""
    if role == 1:
        payload = 36 * RING_BYTES if merged else 32 + 5 * RING_BYTES + 1024
        rows, messages = CLIENT_LAYOUT[mapping]
    elif role == 2:
        payload = (11 if merged else 1) * RING_BYTES
        rows, messages = SERVER_LAYOUT
    else:
        raise ValueError(f"unknown proof role {role}")
    if not data.startswith(MAGIC, payload):
        raise ValueError(f"unexpected compact proof for role {role}")

    fingerprints = 2 * FIELD_BYTES
    fields = {
        "payload": payload,
        "magic_root_fingerprints": len(MAGIC) + DIGEST_BYTES + fingerprints,
        "masked_gkr_and_carry": FIELD_BYTES * messages,
        "packing": 129 * FIELD_BYTES,
        "polygero_response": FIELD_BYTES * (3 * K + S - QUERIES),
        "opened_rows": rows * QUERIES * FIELD_BYTES,
        "nonces": DIGEST_BYTES * QUERIES,
        "frontier_count": 8,
        "seal": DIGEST_BYTES,
    }
    # The count precedes a variable number of frontier digests and the seal.
    count_end = sum(fields.values()) - fields["seal"]
    count_start = count_end - fields["frontier_count"]
    count = int.from_bytes(data[count_start:count_end], "little")
    fields["merkle_digests"] = DIGEST_BYTES * count
    if sum(fields.values()) != len(data):
        raise ValueError(f"proof {role} length differs from compact layout")

    # Charge the root to the PCS and the fingerprints to the frontend.
    pcs_fields = (
        "polygero_response", "opened_rows", "nonces", "frontier_count", "merkle_digests"
    )
    pcs = DIGEST_BYTES + sum(fields[key] for key in pcs_fields)
    other = (
        len(MAGIC) + fingerprints + fields["masked_gkr_and_carry"]
        + fields["packing"] + fields["seal"]
    )
    if len(data) != pcs + other + payload:
        raise ValueError("wire component mismatch")
    result = {f"wire{role}.{key}_bytes": value for key, value in fields.items()}
    result[f"proof{role}.pcs_bytes"] = pcs
    result[f"proof{role}.other_bytes"] = other
    return result


def record_log(row, name, log):
    """Parse counters after timing, summing the matrix segments."""
    for line in log.splitlines():
        if not line.strip():
            continue
        label = line.split()[0]
        for key, value in re.findall(r"([a-zA-Z0-9_]+)=([0-9.]+)", line):
            if label == "segment":
                metric = f"{name}.public_file.{key}"
                amount = int(value) if key.endswith("_bytes") else float(value)
                row[metric] = row.get(metric, 0) + amount
            elif key.endswith("_bytes"):
                row[key] = int(value)
            elif key.endswith("_ms"):
                row[f"{name}.{label}.{key}"] = float(value)


class Commands:
    """Own the workers, CPU counters and ordered metrics for one trial."""

    def __init__(self, args, binary, directory, stack):
        self.args = args
        self.binary = binary
        self.directory = directory
        self.stack = stack
        self.prefix = "merged-" if args.merged else ""
        self.workers = {}
        self.cpu_ns = {}
        self.row = {}

    def run(self, name, *cmd):
        # Start before dispatch. Each resident worker starts inside its first
        # command's timer, including in merged mode where all work is online.
        start = time.perf_counter_ns()
        role = ROLES.get(name)
        if role and not self.args.cold:
            log = self.resident(role, name, cmd, start)
        else:
            log = self.fresh(role, name, cmd, start)

        first = ("request", "blind-eval") if self.args.merged else ("pre-client", "pre-server")
        if self.args.cold or not role or name in first:
            if f"affinity cpu_id={self.args.cpu}" not in log.splitlines():
                raise RuntimeError("child did not confirm singleton CPU mask")
            self.row[name + ".pinned_cpu"] = self.args.cpu
        record_log(self.row, name, log)

    def resident(self, role, name, cmd, start):
        if role not in self.workers:
            worker = subprocess.Popen(
                [str(self.binary), "worker", self.prefix + role],
                cwd=self.directory,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                text=True,
            )
            self.workers[role] = self.stack.enter_context(worker)
        proc = self.workers[role]
        proc.stdin.write("\t".join([self.prefix + name, *cmd]) + "\n")
        proc.stdin.flush()
        log = ""
        while True:
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError(f"{role} worker stopped during {name}")
            if line == "DONE\n":
                break
            log += line
        self.row[name + ".wall_ms"] = (time.perf_counter_ns() - start) / 1e6

        # Read counters after DONE and before closing the worker's input.
        stats = Path("/proc") / str(proc.pid)
        cpu = int((stats / "schedstat").read_text().split()[0])
        self.row[name + ".cpu_ms"] = (cpu - self.cpu_ns.get(role, 0)) / 1e6
        self.cpu_ns[role] = cpu
        peak = re.search(r"VmHWM:\s+(\d+)", (stats / "status").read_text())
        if peak is None:
            raise RuntimeError(f"missing VmHWM for {role} worker")
        self.row[name + ".rss_kib"] = int(peak[1])
        if name in ("blind-eval", "finalize"):
            proc.stdin.close()
            if proc.wait() != 0:
                raise RuntimeError(f"{role} worker failed")
        return log

    def fresh(self, role, name, cmd, start):
        public = ["--public-file", role + ".public"] if role and not self.args.merged else []
        command = self.prefix + name if role or name == "verify" else name
        with subprocess.Popen(
            [str(self.binary), *public, command, *cmd],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            cwd=self.directory,
        ) as proc:
            # Include startup and teardown. Stop on exit, before decoding
            # the CLI's short, bounded log.
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            wall = (time.perf_counter_ns() - start) / 1e6
            log = proc.stdout.read().decode()
            if proc.returncode:
                raise RuntimeError((name, proc.returncode, log))
        self.row[name + ".wall_ms"] = wall
        self.row[name + ".cpu_ms"] = 1000 * (usage.ru_utime + usage.ru_stime)
        self.row[name + ".rss_kib"] = usage.ru_maxrss
        return log


def size(path):
    return path.stat().st_size


def preprocess(commands):
    """Create a single split slot before the input exists."""
    commands.run("pre-client", "setup", PUBLIC_KEY, "client", "preq")
    commands.run("pre-server", "setup", "server", "preq", "prep")
    wd, row = commands.directory, commands.row
    if size(wd / "preq") != PREQ_BYTES or size(wd / "prep") != PREP_BYTES:
        raise ValueError("unexpected preprocessing packet length")
    row["local_client_pending_bytes"] = size(wd / "client/pending")
    row["local_server_pending_bytes"] = size(next((wd / "server/slots").glob("*/pending")))
    if commands.args.cold:
        for party in ("client", "server"):
            row[f"local_{party}_public_bytes"] = size(wd / f"{party}.public")


def check_matrix_reads(row):
    for stage, volume in PUBLIC_READ_BYTES.items():
        prefix = f"{stage}.public_file."
        if row[prefix + "segment_bytes"] != volume:
            raise RuntimeError(f"matrix cache miss during {stage}")
        row[prefix + "load_ms"] = sum(
            row[prefix + part + "_ms"] for part in ("open", "read", "check")
        )
    row["online.load_ms"] = sum(row[f"{stage}.public_file.load_ms"] for stage in ONLINE_STAGES)


def account_packets(row, wd, mapping, merged):
    for file in ("setup", PUBLIC_KEY, "server/secret.bin", "state", "final"):
        row[file + "_bytes"] = size(wd / file)
    for role, file, key in ((1, "req", "request"), (2, "rsp", "response")):
        if size(wd / file) != row[key + "_bytes"]:
            raise ValueError(f"{key} length differs from CLI report")
        row.update(breakdown((wd / file).read_bytes(), role, mapping, merged))


def aggregate(row, offline_bytes, merged):
    """Sum each trial first. A median of sums can differ from a sum of medians."""
    for metric in ("wall_ms", "cpu_ms"):
        row["client." + metric] = row["request." + metric] + row["finalize." + metric]
        row["server." + metric] = row["blind-eval." + metric]
    for metric in ("wall_ms", "cpu_ms"):
        row["online." + metric] = sum(row[f"{stage}.{metric}"] for stage in ONLINE_STAGES)
    row["online.peak_kib"] = max(row[f"{stage}.rss_kib"] for stage in ONLINE_STAGES)
    row["online.bytes"] = row["request_bytes"] + row["response_bytes"]
    row["offline.bytes"] = offline_bytes
    row["online.pcs_bytes"] = row["proof1.pcs_bytes"] + row["proof2.pcs_bytes"]
    row["online.other_proof_bytes"] = row["proof1.other_bytes"] + row["proof2.other_bytes"]
    row["online.payload_bytes"] = row["wire1.payload_bytes"] + row["wire2.payload_bytes"]
    row["online.nonpcs_bytes"] = row["online.other_proof_bytes"] + row["online.payload_bytes"]
    if row["online.bytes"] != row["online.pcs_bytes"] + row["online.nonpcs_bytes"]:
        raise ValueError("online packet accounting mismatch")
    if row["online.payload_bytes"] != (192_512 if merged else 25_632):
        raise ValueError("unexpected online payload length")

    row["per_slot.bytes"] = row["online.bytes"] + row["offline.bytes"]
    row["first_use.bytes"] = row["per_slot.bytes"] + row[PUBLIC_KEY + "_bytes"]
    for metric in ("wall_ms", "cpu_ms"):
        row["offline." + metric] = (
            0 if merged else row["pre-client." + metric] + row["pre-server." + metric]
        )
        row["per_slot." + metric] = row["offline." + metric] + row["online." + metric]
        row["first_use." + metric] = (
            row["setup." + metric] + row["keygen." + metric] + row["per_slot." + metric]
        )
    row["offline.peak_kib"] = (
        0 if merged else max(row["pre-client.rss_kib"], row["pre-server.rss_kib"])
    )
    row["proofs.bytes"] = row["nizk1_bytes"] + row["nizk2_bytes"]
    if row["proofs.bytes"] != row["online.pcs_bytes"] + row["online.other_proof_bytes"]:
        raise ValueError("proof accounting mismatch")

    # Preparation stays outside the proof total.
    for stage, proof in (
        ("request", "prove1"),
        ("blind-eval", "verify1"),
        ("blind-eval", "prove2"),
        ("finalize", "verify2"),
    ):
        row[proof + ".proof_ms"] = sum(
            row[f"{stage}.{proof}.{part}_ms"]
            for part in ("commit", "project", "keccak", "tree", "backend")
        )


def trial(args, mapping, binary):
    with (
        tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="private-bench-") as tmp,
        ExitStack() as stack,
    ):
        wd = Path(tmp)
        commands = Commands(args, binary, wd, stack)
        run, row = commands.run, commands.row
        run("setup", "setup")
        run("keygen", "setup", "server")
        if not args.merged:
            preprocess(commands)

        (wd / "input").write_bytes(os.urandom(16))
        offline_inputs = () if args.merged else ("client", "prep")
        run("request", "setup", PUBLIC_KEY, *offline_inputs, "input", "state", "req")
        run("blind-eval", "setup", "server", "req", "rsp")
        run("finalize", "setup", PUBLIC_KEY, "state", "req", "rsp", "final")
        if args.cold and not args.merged:
            check_matrix_reads(row)
        offline_files = ("client", "preq", "prep", "client.public", "server.public")
        if args.merged and any((wd / name).exists() for name in offline_files):
            raise ValueError("unexpected offline file")

        # The controls stay outside the phase totals.
        run("eval", "setup", "server", "input", "direct")
        if (wd / "final").read_bytes() != (wd / "direct").read_bytes() or size(wd / "final") != 16:
            raise ValueError("Finalize / Eval mismatch")
        offline_packets = () if args.merged else ("preq", "prep")
        run("verify", "setup", PUBLIC_KEY, *offline_packets, "req", "rsp")
        account_packets(row, wd, mapping, args.merged)
        offline_bytes = 0 if args.merged else size(wd / "preq") + size(wd / "prep")
        aggregate(row, offline_bytes, args.merged)
        return row


def summary_rows(records):
    """Preserve sample column order and report the nearest-rank p95."""
    yield ["metric", "min", "median", "mean", "p95", "max"]
    rank = math.ceil(len(records) * 0.95) - 1
    for key in records[0]:
        values = sorted(row[key] for row in records)
        stats = (
            values[0], statistics.median(values), statistics.mean(values), values[rank], values[-1]
        )
        yield [key, *(round(value, 5) for value in stats)]


def collect(args, mapping, binary, out):
    records = []
    for index in range(-args.warmup, args.samples):
        row = trial(args, mapping, binary)
        print(
            "trial", index + 1, "online_ms", round(row["online.wall_ms"], 2),
            "bytes", row["online.bytes"], "verify=ok equal=ok", flush=True,
        )
        if index < 0:
            continue
        records.append(row)
        with (out / "samples.csv").open("a", newline="") as stream:
            writer = csv.DictWriter(stream, ["trial", *row])
            if index == 0:
                writer.writeheader()
            writer.writerow({"trial": index + 1, **row})
    return records


def main():
    os.chdir(ROOT)
    os.umask(0o077)
    args = parse_args()
    mapping = os.environ["QFRS_MAP"]
    if mapping not in CLIENT_LAYOUT:
        raise ValueError(f"unknown mapping {mapping!r}")
    pin_cpu(args.cpu)
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    binary = Path(os.environ["QFRS_BIN"]).resolve()
    sources = source_paths()
    info = environment(args, mapping, sources, binary)
    (out / "environment.json").write_text(json.dumps(info, indent=2) + "\n")

    records = collect(args, mapping, binary, out)
    if info["sha256"] != hashes(sources, binary):
        raise ValueError("source or binary changed during run")
    with (out / "summary.csv").open("w", newline="") as stream:
        csv.writer(stream).writerows(summary_rows(records))
    (out / "PASS").write_text(
        "All fresh-key trials verified and matched direct Eval. No private data retained.\n"
    )


if __name__ == "__main__":
    main()
