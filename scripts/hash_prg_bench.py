"""Compare HashPRG with SHAKE96 and MDS in serial CPU-pinned runs.

Pass --original to run both controls from a separate unmodified checkout.
Only timing, proof geometry and byte counters leave the work directories.
"""
import argparse
import csv
import io
import json
import math
import os
from pathlib import Path
import statistics
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MAPS = ("hash-prg", "shake96", "mds")
FLAGS = {"optimized": ["--joint-mask", "--tuned", "--aligned"], "default": []}
ROLES = {"prove1": "request", "verify1": "blind-eval", "prove2": "blind-eval", "verify2": "finalize"}
STAGES = ("prepare", "commit", "project", "keccak", "tree", "backend")


def extract(row, cpu):
    if {int(v) for k, v in row.items() if k.endswith(".pinned_cpu")} != {cpu}:
        raise ValueError("unexpected CPU affinity")
    fields = {}
    for role, command in ROLES.items():
        for stage in STAGES:
            fields[f"{role}.{stage}_ms"] = float(row[f"{command}.{role}.{stage}_ms"])
        fields[f"{role}.proof_ms"] = float(row[f"{role}.proof_ms"])
    for side in ("prove", "verify"):
        fields[f"{side}.both_ms"] = sum(fields[f"{side}{i}.proof_ms"] for i in (1, 2))
    for cmd in ("setup", "keygen", "pre-client", "pre-server", "request", "blind-eval",
                "finalize", "eval", "verify", "offline", "online", "per_slot"):
        fields[f"{cmd}.wall_ms"] = float(row.get(f"{cmd}.wall_ms", 0))
    for key in ("preq_bytes", "prep_bytes"):
        fields[key] = int(row.get(key, 0))
    for key, value in row.items():
        if (key.startswith(("wire1.", "wire2.", "proof1.", "proof2.")) or
                key in ("nizk1_bytes", "nizk2_bytes", "request_bytes", "response_bytes",
                        "proofs.bytes", "online.bytes", "offline.bytes", "per_slot.bytes")):
            fields[key] = int(value)
    if fields["preq_bytes"] + fields["prep_bytes"] != fields["offline.bytes"]:
        raise ValueError("preprocessing byte count")
    if not all(math.isfinite(v) and v >= 0 for v in fields.values()):
        raise ValueError("invalid measurement")
    return fields


def write_csv(path, rows):
    f = io.StringIO()
    writer = csv.DictWriter(f, rows[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if path.exists() and path.read_text() == f.getvalue():
        return
    with path.open("x", newline="") as destination:
        destination.write(f.getvalue())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--original", type=Path, default=ROOT)
    parser.add_argument("--cpu", type=int, default=20)
    parser.add_argument("--summarize-only", action="store_true",
                        help="read existing trial directories without launching workers")
    args = parser.parse_args()
    os.umask(0o077)
    os.sched_setaffinity(0, {args.cpu})
    out = args.out.resolve()
    if not args.summarize_only:
        out.mkdir(parents=True)
    samples, summaries = [], []
    for profile, flags in FLAGS.items():
        for schedule in ("split", "merged"):
            groups = {name: [] for name in MAPS}
            builds = {}
            for group in range(3):
                # Rotate the order so every map occupies every position once.
                for name in MAPS[group:] + MAPS[:group]:
                    folder = out / f"{profile}-{schedule}-{name}-{group}"
                    root = ROOT if name == "hash-prg" else args.original.resolve()
                    command = ["bash", "run.sh"]
                    if name != "shake96":
                        command += ["--" + name]
                    command += flags + ["bench", "--cpu", str(args.cpu),
                                        "--warmup", "2", "--samples", "10", "--out", str(folder)]
                    if schedule == "merged":
                        command.append("--merged")
                    print(folder.name, flush=True)
                    if not args.summarize_only:
                        subprocess.run(command, cwd=root, check=True, stdout=subprocess.DEVNULL)
                    meta = json.loads((folder / "environment.json").read_text())
                    if (meta["affinity"] != [args.cpu] or meta["mapping"] != name
                            or meta["protocol"] != schedule or meta["mode"] != "resident"
                            or meta["warmup"] != 2 or meta["samples"] != 10
                            or meta["tuned"] != bool(flags)
                            or meta["layout"] != ("joint-mask" if flags else "original")
                            or meta["gkr"] != ("aligned" if flags else "separate")
                            or builds.setdefault(name, meta["sha256"]) != meta["sha256"]):
                        raise ValueError(f"inconsistent trial metadata at {folder}")
                    if not (folder / "PASS").exists():
                        raise ValueError("unverified batch")
                    with (folder / "samples.csv").open() as f:
                        batch = [extract(row, args.cpu) for row in csv.DictReader(f)]
                    if len(batch) != 10:
                        raise ValueError(f"incomplete batch at {folder}")
                    groups[name].extend(batch)
            for name, rows in groups.items():
                if len(rows) != 30:
                    raise ValueError("incomplete run")
                labels = dict(profile=profile, schedule=schedule, mapping=name, cpu=args.cpu)
                for i, row in enumerate(rows, 1):
                    samples.append(dict(**labels, trial=i, **row))
                for metric, fn in (("median", statistics.median), ("mean", statistics.mean),
                                   ("p95", lambda xs: sorted(xs)[math.ceil(.95 * len(xs)) - 1])):
                    stats = {k: round(fn([row[k] for row in rows]), 6) for k in rows[0]}
                    summaries.append(dict(**labels, statistic=metric, **stats))
    write_csv(out / "hash-prg-samples.csv", samples)
    write_csv(out / "hash-prg-summary.csv", summaries)


if __name__ == "__main__":
    main()
