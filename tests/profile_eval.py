"""Check token stability across all 18 binaries for each mapping.

Run after building the matrix. No timing samples or test secrets are saved.
"""
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def binaries(mapping):
    for layout, pcs, gkr in itertools.product(
        ("", "-packed", "-joint-mask"), ("", "-tuned"), ("", "-joint-gkr", "-aligned")
    ):
        name = "target-" + mapping + layout + pcs + gkr
        yield Path(__file__).resolve().parents[1] / "build" / name / "release" / "beasley-qfrs"


def compare(mapping, root):
    def call(exe, *args):
        subprocess.run([exe, *args], cwd=root, check=True, stdout=subprocess.DEVNULL)

    default = next(binaries(mapping))
    call(default, "setup", "setup")
    call(default, "keygen", "setup", "server")
    pk = "server/public.bin"
    (root / "x").write_bytes(bytes(range(16)))
    call(default, "eval", "setup", "server", "x", "reference")
    expected = (root / "reference").read_bytes()
    if len(expected) != 16:
        raise ValueError("invalid reference token")
    for i, exe in enumerate(binaries(mapping)):
        # Every request uses a fresh blinding row. The key, ledger and input
        # stay fixed for the duration of this local regression experiment.
        req, rsp, state, token = (f"{s}-{i}" for s in ("req", "rsp", "state", "token"))
        call(exe, "merged-request", "setup", pk, "x", state, req)
        call(exe, "merged-blind-eval", "setup", "server", req, rsp)
        call(exe, "merged-verify", "setup", pk, req, rsp)
        call(exe, "merged-finalize", "setup", pk, state, req, rsp, token)
        if (root / token).read_bytes() != expected:
            raise ValueError(f"token mismatch at {exe.parent.parent.name}")
    print("PASS", mapping, "18 independent requests with one key and input")


def main():
    cpu = int(sys.argv[1])
    os.umask(0o077)
    os.sched_setaffinity(0, {cpu})
    os.environ["QFRS_EXPECT_CPU"] = str(cpu)
    for mapping in ("mds", "shake96"):
        with tempfile.TemporaryDirectory() as folder:
            compare(mapping, Path(folder))


if __name__ == "__main__":
    main()
