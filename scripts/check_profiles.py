"""Reproduce the single-field PCS checks for Beasley's experimental profiles.

Run at the repository root with python3 -I -B scripts/check_profiles.py.
See the pinned Longfellow rust/tools/src/bin/zk_tool/profiles.rs, in
particular baseline_budget and the universal rank test. This checks only
the integer inequalities. It cannot certify the VOPRF or its frontend.
"""
from functools import lru_cache
from math import comb, log2
from pathlib import Path
import os
import runpy


def check(k, s, n, t):
    if not (0 < 2 * t < k and max(2 * k + s, k + 2 * s + 1) <= n):
        raise ValueError("geometry outside the single-field test")
    # Each probability is a ratio of positive integers. Compare only by
    # cross multiplication, reserving logarithms for human-readable output.
    terms = (
        (comb(n, k + 2 * s + 1), 1 << (128 * (s + 1)), 130),
        (comb(max(k + 2 * s + 1, 2 * k + s) - 1, t), comb(n, t), 130),
        (comb(k + 2 * s - 1, t), comb(n, t), 260),
    )
    for label, (num, den, bits) in zip(("rank", "opening", "overlap"), terms):
        if num << bits > den:
            raise ValueError(f"{label} budget failed for {(k, s, n, t)}")
    return tuple(round(log2(d) - log2(a), 2) for a, d, _ in terms)


@lru_cache(maxsize=None)
def expected_hashes(n, t):
    """Expected frontier size for t distinct uniform queries, leaves n..2n."""
    total = comb(n, t)
    sizes = [0] * n + [1] * n
    counts = {}
    for i in range(n - 1, 0, -1):
        size = sizes[2 * i] + sizes[2 * i + 1]
        sizes[i] = size
        counts[size] = counts.get(size, 0) + 1
    reached = sum(m * (total - comb(n - a, t)) for a, m in counts.items())
    # Exactly t-1 reached internal nodes have both children reached.
    return reached / total - (t - 1)


def inspect(g):
    k, s, n, t = (g[key] for key in ("k", "s", "n", "t"))
    bounds = check(k, s, n, t)
    rows = (g["witness_cells"] + k - t - 1) // (k - t)
    pcs = 40 + 16 * (3 * k + s + t * rows) + 32 * (t + expected_hashes(n, t))
    return pcs + 2136 + 16 * g["messages"], bounds


def main():
    # A known counterexample to reusing the baseline degree at a larger k.
    try:
        check(383, 12, 2681, 84)
    except ValueError as err:
        if "rank" not in str(err):
            raise
    else:
        raise RuntimeError("rank regression went undetected")
    os.environ.update(QFRS_TUNED="1", QFRS_NIZK="baseline")
    print("map layout gkr role k s n t  -log2(rank, opening, overlap)  expected_proof_B")
    for layout in ("original", "packed", "joint-mask"):
        for gkr in ("separate", "joint-gkr", "aligned"):
            os.environ.update(QFRS_LAYOUT=layout, QFRS_GKR=gkr)
            bench = runpy.run_path(str(Path(__file__).with_name("bench.py")))
            for mapping in ("mds", "shake96", "hash-prg"):
                for role in (1, 2):
                    g = bench["geometry"](role, mapping)
                    size, bounds = inspect(g)
                    print(mapping, layout, gkr, role, g["k"], g["s"], g["n"],
                          g["t"], *bounds, round(size))
    print("nizk role k s n t  -log2(rank, opening, overlap)  expected_proof_B")
    for profile in ("pcs", "binding-only", "binding"):
        os.environ.update(QFRS_NIZK=profile, QFRS_LAYOUT="joint-mask", QFRS_GKR="aligned")
        bench = runpy.run_path(str(Path(__file__).with_name("bench.py")))
        for role in bench["PROOF_ROLES"]:
            g = bench["geometry"](role, "hash-prg")
            size, bounds = inspect(g)
            print(profile, role, g["k"], g["s"], g["n"], g["t"], *bounds, round(size))
    print("PASS all tuned profiles satisfy the three integer inequalities")


if __name__ == "__main__":
    main()
