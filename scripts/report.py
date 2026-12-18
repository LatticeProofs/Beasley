"""Validate the full acceptance matrix and export only numbers and public identifiers."""
import csv
import hashlib
import json
import math
import statistics
import sys
from pathlib import Path

VARIANTS = {
    "baseline": ("original", False, "separate"),
    "A": ("packed", False, "separate"),
    "AB": ("joint-mask", False, "separate"),
    "ABC": ("joint-mask", True, "separate"),
    "ABCD": ("joint-mask", True, "joint-gkr"),
    "ABCDE": ("joint-mask", True, "aligned"),
    "C": ("original", True, "separate"),
    "CD": ("original", True, "joint-gkr"),
    "CDE": ("original", True, "aligned"),
}
METRICS = (
    "offline.wall_ms", "client.wall_ms", "server.wall_ms", "online.wall_ms",
    "per_slot.wall_ms", "request.wall_ms", "finalize.wall_ms", "eval.wall_ms",
    "verify.wall_ms", "first_use.wall_ms", "online.cpu_ms", "online.peak_kib",
    "offline.bytes", "online.payload_bytes", "online.pcs_bytes",
    "online.other_proof_bytes", "proofs.bytes", "online.bytes", "per_slot.bytes",
    "request_bytes", "response_bytes", "nizk1_bytes", "nizk2_bytes",
    "proof1.pcs_bytes", "proof2.pcs_bytes", "proof1.other_bytes", "proof2.other_bytes",
    "wire1.payload_bytes", "wire2.payload_bytes", "first_use.bytes",
)
IDENTITY = ("variant", "mapping", "schedule", "process", "cpu")


def groups():
    for mapping in ("mds", "shake96"):
        for process in ("cold", "resident"):
            for schedule in ("split", "merged"):
                for variant in VARIANTS:
                    if (process, schedule) == ("cold", "split") or variant in ("baseline", "ABCDE"):
                        yield variant, mapping, schedule, process


def require(ok, label):
    if not ok:
        raise ValueError(label)


def validate(row, cpu, layout, schedule):
    pins = [int(v) for k, v in row.items() if k.endswith(".pinned_cpu")]
    require(pins and set(pins) == {cpu}, "affinity drift")
    values = {k: float(row[k]) if k.endswith("_ms") else int(row[k]) for k in METRICS}
    require(all(math.isfinite(v) and v >= 0 for v in values.values()), "invalid metric")
    payload = {"original": 192544, "packed": 114720, "joint-mask": 90160}[layout]
    offline = {"original": 166912, "packed": 89088, "joint-mask": 65536}[layout]
    if schedule == "merged":
        offline, payload = 0, payload - 32
    require(values["offline.bytes"] == offline, "offline payload")
    require(values["online.payload_bytes"] == payload - offline, "online payload")
    proof = values["online.pcs_bytes"] + values["online.other_proof_bytes"]
    require(values["proofs.bytes"] == proof == values["nizk1_bytes"] + values["nizk2_bytes"],
            "proof mismatch")
    require(values["per_slot.bytes"] == proof + payload == values["online.bytes"] + offline,
            "slot mismatch")
    for role, packet in ((1, "request"), (2, "response")):
        part = values[f"proof{role}.pcs_bytes"] + values[f"proof{role}.other_bytes"]
        require(part == values[f"nizk{role}_bytes"], "role proof mismatch")
        require(part + values[f"wire{role}.payload_bytes"] == values[packet + "_bytes"],
                "packet mismatch")
    return [values[k] for k in METRICS]


def main(root):
    samples, summary, builds = [], [], []
    common = None
    for group in groups():
        variant, mapping, schedule, process = group
        d = root / "-".join(group)
        require((d / "PASS").is_file(), f"no PASS for {d}")
        meta = json.loads((d / "environment.json").read_text())
        cpu = meta["cpu"]
        require(meta["affinity"] == [cpu], "non-singleton CPU")
        require((meta["mapping"], meta["protocol"], meta["mode"]) == group[1:], "wrong group")
        require((meta["layout"], meta["tuned"], meta["gkr"]) == VARIANTS[variant], "wrong build")
        require((meta["samples"], meta["warmup"]) == (30, 3), "wrong sample count")
        hashes = meta["sha256"].copy()
        binary = hashes.pop("beasley-qfrs")
        source = hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()
        control = (cpu, source, meta["model"], meta["rustc"], meta["flags"], meta["longfellow"])
        if common is None:
            common = control
        require(common == control, "inconsistent sources, toolchain or host")
        with (d / "samples.csv").open(newline="") as stream:
            rows = list(csv.DictReader(stream))
        require([int(r["trial"]) for r in rows] == list(range(1, 31)), "trial order")
        numbers = [validate(r, cpu, meta["layout"], schedule) for r in rows]
        key = [*group, cpu]
        builds.append(key + [source, binary])
        samples.extend(key + [i, *row] for i, row in enumerate(numbers, 1))
        for kind, fn in (("median", statistics.median), ("p95", lambda x: sorted(x)[28])):
            summary.append(key + [kind, *(round(fn(col), 5) for col in zip(*numbers))])
    for name, columns, records in [
        ("summary", ["statistic", *METRICS], summary),
        ("samples", ["trial", *METRICS], samples),
        ("builds", ["source_manifest_sha256", "executable_sha256"], builds),
    ]:
        with (root / f"communication-{name}.csv").open("w", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow([*IDENTITY, *columns])
            writer.writerows(records)
    print(f"PASS {len(builds)} groups, {len(samples)} checked trials, CPU {common[0]}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
