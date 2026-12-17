"""One-exchange protocol, replay races and split/merged domain separation."""

import hashlib
import sys
from pathlib import Path

# Isolated Python excludes the script directory. Add only this trusted directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import CLI, DOMAIN, OTHER, PK, RING, check, flip, ledger, slot


def request(cli, suffix=""):
    state, req = "state" + suffix, "req" + suffix
    cli.accept("merged-request", "setup", PK, "input", state, req)
    check(Path(state).stat().st_size == 16 + 1280 + 32, "merged client state length")
    cli.accept("merged-verify-request", "setup", PK, req)
    return Path(req).read_bytes()


def bad_eval(cli, label, req, server="a", reason=b""):
    cli.reject(label, "merged-blind-eval", "setup", server, req, "bad.reply",
               absent=("bad.reply",), reason=reason)


def as_split(req):
    # Reframe the same C_x, c_r, d_x and proof. No new proof is generated.
    cx, cr = req[:5 * RING], req[5 * RING:30 * RING]
    head, mid, tail = (
        req[30 * RING:35 * RING],
        req[35 * RING:35 * RING + 1024],
        req[35 * RING + 1024:36 * RING],
    )
    return cr + head + tail, slot(cr) + cx + mid + req[36 * RING:]


def as_merged(preq, req):
    cr, head, tail = preq[:25 * RING], preq[25 * RING:30 * RING], preq[30 * RING:]
    check(len(preq) == 125952 and req[:32] == slot(cr), "split framing")
    return (req[32:32 + 5 * RING] + cr + head + req[32 + 5 * RING:32 + 5 * RING + 1024]
            + tail + req[32 + 5 * RING + 1024:])


def main():
    cli = CLI(sys.argv[1], merged=True)
    cli.setup()
    for n in (15, 17):
        Path("bad.input").write_bytes(bytes(n))
        cli.reject("wrong input length", "merged-request", "setup", PK, "bad.input",
                   "bad.state", "bad.req", absent=("bad.state", "bad.req"))
    req = request(cli)
    j = slot(req[5 * RING:30 * RING])
    state = Path("state").read_bytes()
    cli.reject("wrong setup", "merged-verify-request", "other.setup", PK, "req")
    cli.reject("wrong public key", "merged-verify-request", "setup", OTHER, "req")
    bad_eval(cli, "wrong server", "req", "b")
    cli.check_mutations(req, client=True)
    for offset in (0, 5 * RING, 35 * RING, -1):
        Path("bad.req").write_bytes(flip(req, offset))
        bad_eval(cli, "invalid request spent a slot", "bad.req")
        ledger()
    print("PASS merged input, public key, NIZK1 and no slots on bad requests", flush=True)

    cli.accept("merged-blind-eval", "setup", "a", "req", "resp")
    ledger(used=(j,))
    bad_eval(cli, "merged replay", "req", reason=b"replayed c_r")
    cli.accept("merged-verify", "setup", PK, "req", "resp")
    cli.accept("merged-finalize", "setup", PK, "state", "req", "resp", "out")
    direct = cli.check_eval()
    resp = Path("resp").read_bytes()
    cli.check_mutations(resp, client=False)
    for offset in (0, 10 * RING, -1):
        Path("bad.resp").write_bytes(flip(resp, offset))
        cli.reject("public response check", "merged-verify", "setup", PK, "req", "bad.resp")
    cli.reject("public request check", "merged-verify", "setup", PK, "bad.req", "resp")
    cli.bad_final("modified request", "state", "bad.req", "resp")
    for data in (flip(state, 0), flip(state, 16), flip(state, -33), flip(state, -1),
                 state[:-1], state + bytes(1)):
        Path("bad.state").write_bytes(data)
        cli.bad_final("modified client state", "bad.state", "req", "resp")
    ledger(used=(j,))
    print("PASS merged NIZK2, public verification, local binding, replay and direct Eval", flush=True)

    # Reblind the same input. Concurrent uses must have exactly one winner.
    req2 = request(cli, "2")
    j2 = slot(req2[5 * RING:30 * RING])
    check(j2 != j, "blinding repeated")
    cli.bad_final("swapped state", "state2", "req", "resp")
    cli.bad_final("swapped response", "state2", "req2", "resp")
    cli.reject("swapped request", "merged-verify", "setup", PK, "req2", "resp")
    winner = cli.race()
    ledger(used=(j, j2))
    cli.accept("merged-verify", "setup", PK, "req2", winner)
    cli.accept("merged-finalize", "setup", PK, "state2", "req2", winner, "out2")
    check(Path("out2").read_bytes() == direct, "reblinded Eval mismatch")
    print("PASS merged two-process race and reblinding", flush=True)

    # Same key and statement, different FS domain. A consumed merged slot
    # cannot be reopened by split preprocessing, even with a different d_x.
    preq, split = as_split(req)
    check(as_merged(preq, split) == req, "request reassembly")
    Path("cross.preq").write_bytes(preq)
    Path("cross.req").write_bytes(split)
    cli.reject("merged proof as split", "verify-request", "setup", PK, "cross.preq", "cross.req")
    for data in (preq, flip(preq, -1)):
        Path("used.preq").write_bytes(data)
        cli.reject("split reopened merged slot", "pre-server", "setup", "a", "used.preq",
                   "bad.prep", absent=("bad.prep",), reason=b"replayed c_r")
    ledger(used=(j, j2))

    # Exercise the response domain independently of NIZK1. A local split
    # fixture binds the same request and the exact v from the merged packet.
    # Split Finalize checks NIZK2 directly after the local state check.
    body = state[:16 + 1280] + preq + resp[:10 * RING]
    tag = hashlib.sha256(DOMAIN + b"split-client-state/v2" + Path(PK).read_bytes()
                         + body + split).digest()
    Path("cross.state").write_bytes(body + tag)
    Path("cross.resp").write_bytes(resp[10 * RING:])
    error = cli.reject("merged response as split", "finalize", "setup", PK, "cross.state",
                       "cross.req", "cross.resp", "bad.out", absent=("bad.out",))
    check(b"wrong local state" not in error and b"slot mismatch" not in error,
          "cross-domain test did not reach the response verifier")

    # A valid merged request must not take over a pending split reservation.
    req3 = request(cli, "3")
    preq3, _ = as_split(req3)
    j3 = slot(preq3[:25 * RING])
    Path("reserved.preq").write_bytes(preq3)
    cli.accept("pre-server", "setup", "a", "reserved.preq", "reserved.prep")
    ledger(used=(j, j2), pending=(j3,))
    bad_eval(cli, "merged used pending split slot", "req3", reason=b"replayed c_r")
    ledger(used=(j, j2), pending=(j3,))

    # Reverse the conversion with an authentic split proof generated here.
    cli.accept("pre-client", "setup", PK, "client", "split.preq")
    cli.accept("pre-server", "setup", "a", "split.preq", "split.prep")
    cli.accept("request", "setup", PK, "client", "split.prep", "input", "split.state", "split.req")
    cli.accept("verify-request", "setup", PK, "split.preq", "split.req")
    sreq = Path("split.req").read_bytes()
    mixed = as_merged(Path("split.preq").read_bytes(), sreq)
    check(as_split(mixed) == (Path("split.preq").read_bytes(), sreq), "split reassembly")
    Path("mixed.req").write_bytes(mixed)
    cli.reject("split proof as merged", "merged-verify-request", "setup", PK, "mixed.req")
    ledger(used=(j, j2), pending=(j3, sreq[:32]))
    print("PASS merged and split domain separation and shared slot ledger")
    cli.finish()


if __name__ == "__main__":
    main()
