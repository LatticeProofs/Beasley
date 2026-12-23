#!/usr/bin/env python3
"""Rotate the four single-input HashPRG builds on a single logical CPU."""
import argparse
import csv
import json
import os
from pathlib import Path
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILDS = {
    "baseline": [],
    "pcs": ["--nizk-pcs"],
    "binding-only": ["--binding-rows"],
    "binding": ["--nizk-pcs", "--binding-rows"],
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cpu", type=int, default=20)
    p.add_argument("--samples", type=int, default=30)
    p.add_argument("--warmup", type=int, default=3)
    args = p.parse_args()
    if args.warmup < 0 or args.samples < 1:
        p.error("invalid sample counts")
    args.out = args.out.resolve()
    os.chdir(ROOT)
    os.umask(0o077)
    args.out.mkdir(parents=True, exist_ok=False)
    os.environ.setdefault("RUSTFLAGS", "-C target-cpu=native")
    base = ["bash", "run.sh", "--hash-prg", "--joint-mask", "--tuned", "--aligned"]
    for flags in BUILDS.values():
        subprocess.run([*base, *flags, "build"], check=True)
    os.environ.update(QFRS_MAP="hash-prg", QFRS_LAYOUT="joint-mask", QFRS_TUNED="1",
                      QFRS_GKR="aligned", MALLOC_MMAP_THRESHOLD_="33554432",
                      MALLOC_TRIM_THRESHOLD_="67108864", GLIBC_TUNABLES="glibc.malloc.hugetlb=1")
    args.cold = False
    data = {}
    for name in BUILDS:
        os.environ["QFRS_NIZK"] = name
        code = runpy.run_path(str(ROOT / "scripts" / "bench.py"))
        code["pin_cpu"](args.cpu)
        suffix = "" if name == "baseline" else "-nizk-" + name
        binary = ROOT / "build" / ("target-hash-prg-joint-mask-tuned-aligned" + suffix) / "release/beasley-qfrs"
        data[name] = code, binary
    for mode in ("merged", "split"):
        args.merged = mode == "merged"
        results = {name: [] for name in data}
        meta = {}
        for name, (code, binary) in data.items():
            sources = code["source_paths"]() + [Path("scripts/nizk_bench.py")]
            info = code["environment"](args, "hash-prg", sources, binary)
            info["order"] = "cyclic rotation of baseline, pcs, binding-only, binding; warmups included"
            meta[name] = info
        for index in range(args.samples + args.warmup):
            order = list(data)
            offset = index % len(order)
            for name in order[offset:] + order[:offset]:
                code, binary = data[name]
                os.environ["QFRS_NIZK"] = name
                row = code["trial"](args, "hash-prg", binary)
                if name.startswith("binding"):
                    first = ("request", "blind-eval") if args.merged else ("pre-client", "pre-server")
                    for cmd in first:
                        if cmd + ".verify_key.total_ms" not in row:
                            raise RuntimeError("missing first-use validation")
                    if "finalize.verify_key.total_ms" in row:
                        raise RuntimeError("certificate cache miss")
                if index >= args.warmup:
                    results[name].append(row)
            print(mode, index + 1, "all four verified and matched Eval", flush=True)
        for name, records in results.items():
            code, binary = data[name]
            if meta[name]["sha256"] != code["hashes"](sources, binary):
                raise RuntimeError("sources or binary changed during sampling")
            out = args.out / mode / name
            out.mkdir(parents=True)
            (out / "environment.json").write_text(json.dumps(meta[name], indent=2) + "\n")
            with (out / "samples.csv").open("w", newline="") as f:
                writer = csv.DictWriter(f, ["trial", *records[0]], lineterminator="\n")
                writer.writeheader()
                for i, row in enumerate(records, 1):
                    writer.writerow({"trial": i, **row})
            with (out / "summary.csv").open("w", newline="") as f:
                csv.writer(f, lineterminator="\n").writerows(code["summary_rows"](records))
    print("PASS all comparisons")


if __name__ == "__main__":
    main()
