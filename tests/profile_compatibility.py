"""Check every ordered pair of builds after scripts/acceptance.sh test.

Each of 72 honest exchanges is verified by its own build. The other
35 builds must reject its request, full transcript and finalization.
A rejection may happen in framing, state binding or proof verification.
"""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

binaries = runpy.run_path(str(Path(__file__).with_name("profile_eval.py")))["binaries"]
PK = "server/public.bin"


def call(folder, exe, *args, reject=False):
    result = subprocess.run([exe, *args], cwd=folder, stdin=subprocess.DEVNULL,
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if reject:
        ok = result.returncode == 1 and result.stderr.startswith(b"rejected: ")
    else:
        ok = result.returncode == 0
    if not ok:
        raise RuntimeError(f"{exe.parent.parent.name} {args[0]} exit {result.returncode}")


def exchange(folder, producer, peers, merged):
    def issue(*args):
        call(folder, producer, *args)

    issue("setup", "setup")
    issue("keygen", "setup", "server")
    preq = offline = ()
    prefix = "merged-" if merged else ""
    if not merged:
        issue("pre-client", "setup", PK, "client", "preq")
        issue("pre-server", "setup", "server", "preq", "prep")
        preq, offline = ("preq",), ("preq", "prep")
    (folder / "x").write_bytes(os.urandom(16))
    extra = () if merged else ("client", "prep")
    issue(prefix + "request", "setup", PK, *extra, "x", "state", "req")
    issue(prefix + "blind-eval", "setup", "server", "req", "resp")
    check_req = (prefix + "verify-request", "setup", PK, *preq, "req")
    check_both = (prefix + "verify", "setup", PK, *offline, "req", "resp")
    finalize = (prefix + "finalize", "setup", PK, "state", "req", "resp")
    issue(*check_req)
    issue(*check_both)
    issue(*finalize, "out")
    issue("eval", "setup", "server", "x", "direct")
    token = (folder / "out").read_bytes()
    if len(token) != 16 or token != (folder / "direct").read_bytes():
        raise ValueError("honest exchange disagrees with Eval")

    for peer in peers:
        if peer == producer:
            continue
        for command in (check_req, check_both, (*finalize, "foreign")):
            call(folder, peer, *command, reject=True)
        if (folder / "foreign").exists():
            raise ValueError("rejection wrote a token")


def main(cpu):
    os.umask(0o077)
    os.sched_setaffinity(0, {cpu})
    os.environ["QFRS_EXPECT_CPU"] = str(cpu)
    peers = [*binaries("shake96"), *binaries("mds")]
    if len(set(peers)) != 36 or not all(os.access(p, os.X_OK) for p in peers):
        raise ValueError("build all 36 profiles first")
    for merged in (False, True):
        for exe in peers:
            with tempfile.TemporaryDirectory() as root:
                exchange(Path(root), exe, peers, merged)
            print("PASS", "merged" if merged else "split", exe.parent.parent.name, flush=True)
    print("PASS 72 honest exchanges and 7,560 cross-build rejections")


if __name__ == "__main__":
    main(int(sys.argv[1]))
