#!/usr/bin/env python3
"""Recompute Beasley performance tables from a verified, single-core run."""

import argparse
import csv
import io
from decimal import Decimal as D, ROUND_HALF_UP
from pathlib import Path
import re
from statistics import median
import sys

TRIALS = 10
JOINT, SEPARATE = "JointAligned", "Separate"
PRESETS = {5: "B2-256", 6: "B2-256", 9: "Q64-256", 11: "Q64-256"}
ROWS = [(m, s) for m in PRESETS for s in ((JOINT,) if m <= 6 else (JOINT, SEPARATE))]
TIMES = ["request", "blindeval", "finalize", "prove1", "verify1", "lattice",
         "prove2", "verify2", "semi_blindeval", "eval", "setup", "keygen"]
SIZES = ["pi1", "pi2", "request", "response", "semi_response", "pk",
         "raw_request", "raw_response", "semi_request", "semi_pi1"]
FIELDS = (["preset", "m", "schedule", "trial"] + [k + "_ns" for k in TIMES]
          + [k + "_bytes" for k in SIZES[:5]] + ["verified"]
          + [k + "_bytes" for k in SIZES[5:]])


def payload(m):
    """Bytes before proofs and framing. The public key excludes the public seeds."""
    poly = 4096 if m <= 6 else 7296  # 512 coefficients at 64 or 114 bits
    c1 = (3 if m == 5 else 4) * poly if m <= 6 else (4 if m == 9 else 5) * 3648
    c2 = (3 if m == 5 else 4) * poly if m <= 6 else (3 if m == 9 else 4) * 3648
    return dict(pk_bytes=c2 + 32, raw_request_bytes=c1 + m * poly,
                raw_response_bytes=(2 * m + 1) * poly, offline_bytes=c1 + 2 * m * poly)


def parse(row, configurations=ROWS, trials=TRIALS):
    if None in row or None in row.values():
        raise ValueError("wrong column count")
    if row["verified"] != "true":
        raise ValueError("verification failed or missing")
    for k in FIELDS:
        if k in ("preset", "schedule", "verified"):
            continue
        if not re.fullmatch(r"[1-9][0-9]{0,18}", row[k]):
            raise ValueError(f"expected a positive integer in {k}")
        row[k] = int(row[k])
    m, schedule = row["m"], row["schedule"]
    if (m, schedule) not in configurations or row["preset"] != PRESETS[m]:
        raise ValueError("unexpected preset, rank or schedule")
    if row["trial"] > trials:
        raise ValueError("unexpected trial number")
    expected = payload(m)
    for key in ("pk_bytes", "raw_request_bytes", "raw_response_bytes"):
        if row[key] != expected[key]:
            raise ValueError(f"{key} differs from the prescribed packed payload")
    if row["request_bytes"] != row["raw_request_bytes"] + row["pi1_bytes"]:
        raise ValueError("request size differs from payload plus client proof")
    if row["response_bytes"] != row["raw_response_bytes"] + row["pi2_bytes"]:
        raise ValueError("response size differs from payload plus server proof")
    if row["semi_request_bytes"] != row["raw_request_bytes"] + row["semi_pi1_bytes"]:
        raise ValueError("inconsistent semi-honest request size")
    if row["semi_response_bytes"] != row["raw_response_bytes"]:
        raise ValueError("unexpected semi-honest response size")
    if (row["request_ns"] < row["prove1_ns"] or row["finalize_ns"] < row["verify2_ns"]
            or row["blindeval_ns"] < row["verify1_ns"] + row["lattice_ns"] + row["prove2_ns"]):
        raise ValueError("timed components exceed their enclosing phase")
    row["total_bytes"] = row["request_bytes"] + row["response_bytes"]
    row["semi_total_bytes"] = row["semi_request_bytes"] + row["semi_response_bytes"]
    return (m, schedule), row["trial"]


def read_trials(stream, configurations, trials):
    groups = {key: {} for key in configurations}
    reader = csv.DictReader(stream, strict=True)
    header = reader.fieldnames or []
    if len(header) != len(FIELDS) or set(header) != set(FIELDS):
        raise ValueError("wrong CSV columns. Expected " + ",".join(FIELDS))
    for row in reader:
        try:
            key, trial = parse(row, groups, trials)
            if trial in groups[key]:
                raise ValueError("duplicate trial")
            groups[key][trial] = row
        except ValueError as e:
            raise ValueError(f"CSV line {reader.line_num}: {e}") from e
    for (m, schedule), runs in groups.items():
        if len(runs) != trials:
            raise ValueError(f"m={m}, {schedule} requires {trials} distinct trials, found {len(runs)}")
    return groups


def read_samples(path):
    with Path(path).open(newline="", encoding="utf-8") as stream:
        groups = read_trials(stream, ROWS, TRIALS)
    results = {}
    for (m, schedule), runs in groups.items():
        def med(field):
            return median(D(row[field]) for row in runs.values())
        data = {k + "_ms": med(k + "_ns") / 1_000_000 for k in TIMES}
        for k in SIZES + ["total", "semi_total"]:
            data[k + "_kib"] = med(k + "_bytes") / 1024
        data["client_ms"] = data["request_ms"] + data["finalize_ms"]
        data["offline_kib"] = D(payload(m)["offline_bytes"]) / 1024
        # Estimate for the split variant before the variable-length slot identifier.
        data["online_kib"] = data["total_kib"] - data["offline_kib"] + D(16) / 1024
        results[m, schedule] = data
    return results


def fmt(value, digits=2):
    return str(value.quantize(D(1).scaleb(-digits), rounding=ROUND_HALF_UP))


def derived(results):
    b = results[5, JOINT]
    q, sep = results[9, JOINT], results[9, SEPARATE]
    values = {}
    for field in ["prove1_ms", "verify1_ms", "lattice_ms", "prove2_ms", "verify2_ms",
                  "semi_blindeval_ms", "semi_total_kib", "eval_ms", "setup_ms", "keygen_ms"]:
        values["B2-256.m5." + field] = fmt(b[field])
    values["B2-256.m5.client_hours_per_million"] = fmt(b["client_ms"] * 1_000_000 / 3_600_000, 1)
    values["B2-256.m5.gib_per_million"] = fmt(b["total_kib"] * 1_000_000 / 1024**2, 1)
    for field in ["total_kib", "request_ms", "pi1_kib"]:
        change = (q[field] - sep[field]) * 100 / sep[field]
        values["Q64-256.m9." + field + "_change_pct"] = fmt(change, 1)
    for m in (9, 11):
        values[f"Q64-256.m{m}.estimated_online_kib_excluding_slot_id"] = fmt(results[m, JOINT]["online_kib"])
    return values


def reports(results):
    files = {}
    sections = ["# Beasley measurements", "",
                f"Each row summarizes {TRIALS} verified trials. Times are in milliseconds. "
                "Sizes are in KiB (1,024 bytes), excluding transport framing. "
                "Each statistic uses the original observations before rounding.", ""]

    def table(name, title, header, rows):
        stream = io.StringIO()
        csv.writer(stream, lineterminator="\n").writerows([header] + rows)
        files[name + ".csv"] = stream.getvalue()
        sections.extend(["## " + title, "", "| " + " | ".join(header) + " |",
                         "| " + " | ".join(["---"] * len(header)) + " |"])
        sections.extend("| " + " | ".join(row) + " |" for row in rows)
        sections.append("")

    def selected(fields, all_schedules=False):
        keys = ROWS if all_schedules else [(m, JOINT) for m in PRESETS]
        return [[PRESETS[m], str(m)] + ([s] if all_schedules else [])
                + [fmt(results[m, s][f]) for f in fields] for m, s in keys]

    fields = ["client_ms", "blindeval_ms", "total_kib"]
    table("table1", "Table 1, Beasley rows", ["preset", "m"] + fields, selected(fields))
    sections.extend(["JointAligned uses one request and one reply. Client time is the sum of "
                     "the Request and Finalize medians. Server time is the BlindEval median.", ""])
    fields = ["raw_request_kib", "raw_response_kib", "pk_kib"]
    table("table3_payloads", "Table 3, raw payloads", ["preset", "m"] + fields, selected(fields))
    sections.extend(["The raw payloads exclude proofs. The public key excludes the 64 bytes of public seeds.", ""])
    fields = ["request_ms", "blindeval_ms", "finalize_ms", "pi1_kib", "pi2_kib", "request_kib", "total_kib"]
    table("table5", "Table 5, single-core protocol", ["preset", "m", "schedule"] + fields, selected(fields, True))
    sections.extend(["The total is the median of request plus response within each trial. "
                     "Component medians can sum to a different value.", ""])
    table("derived", "Phase measurements and derived values", ["metric", "value"],
          [list(item) for item in derived(results).items()])
    sections.extend(["Setup expands both commitment keys and prepares their transforms. "
                     "Setup and KeyGen are measured separately from online phases. "
                     "Percentage changes compare JointAligned with Separate at rank 9, "
                     "relative to Separate. The million-query estimates scale the rank-5 "
                     "client time and total communication linearly. Split estimates subtract "
                     "the commitment and server vector, then add the 16-byte masked input. "
                     "The split protocol is not timed.", ""])
    files["summary.md"] = "\n".join(sections)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=Path, help="CSV with one row per measured trial")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path, help="write tables and summary here")
    group.add_argument("--check", type=Path, help="compare with existing tables and summary")
    args = parser.parse_args()
    try:
        files = reports(read_samples(args.samples))
        if args.check:
            differences = [name for name, text in files.items()
                           if (args.check / name).read_bytes() != text.encode("utf-8")]
            if differences:
                raise ValueError("report mismatch in " + ", ".join(differences))
            print(f"Verified {len(files)} reports against {len(ROWS)*TRIALS} trials.")
        else:
            args.out.mkdir(parents=True, exist_ok=True)
            for name, text in files.items():
                (args.out / name).write_bytes(text.encode("utf-8"))
            print(f"Wrote {len(files)} reports to {args.out}.")
    except (ValueError, OSError, csv.Error) as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
