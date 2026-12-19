"""Two-phase protocol, offline mask privacy and single-use slots."""

import sys
from pathlib import Path

# Isolated Python excludes the script directory. Add only this trusted directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import (
    CLI, CLIENT_PENDING, CR, CX, DX, HEAD, JOINT, ONLINE, OTHER, PK, PREP, PREQ,
    Q, RING, SERVER_PENDING, check, flip, ledger, noncanonical, slot,
)


def offline(cli, suffix):
    client, preq, prep = "client" + suffix, "preq" + suffix, "prep" + suffix
    cli.accept("pre-client", "setup", PK, client, preq)
    packet = Path(preq).read_bytes()
    check(len(packet) == PREQ, "incorrect pre-client packet length")
    local = (Path(client) / "pending").read_bytes()
    check(len(local) == CLIENT_PENDING, "client slot size")
    d0 = local[CR + CX:CR + CX + DX]
    mask = d0[HEAD:HEAD + ONLINE]
    check(packet == local[:CR] + d0[:HEAD] + d0[HEAD + ONLINE:], "public fragment")
    check(mask not in packet, "offline input mask disclosure")
    if JOINT and not suffix:
        # Exercise a valid b with both words larger than q. The harness
        # chooses x locally and keeps it unchanged for the reblinding test.
        Path("input").write_bytes(bytes(b ^ 0xff for b in mask))
    cli.accept("pre-server", "setup", "a", preq, prep)
    check(Path(prep).stat().st_size == PREP, "incorrect pre-server packet length")
    return slot(packet[:CR])


def online(cli, suffix, j):
    state, req = "state" + suffix, "req" + suffix
    local = (Path("client" + suffix) / "pending").read_bytes()
    offset = CR + CX + HEAD
    mask = local[offset:offset + ONLINE]
    raw = Path("input").read_bytes()
    cli.accept("request", "setup", PK, "client" + suffix, "prep" + suffix, "input", state, req)
    check(len(mask) == ONLINE, "online mask length")
    check(Path(state).stat().st_size == 16 + 1280 + PREQ + PREP + 32, "split state layout")
    if JOINT:
        expected = bytes(x ^ y for x, y in zip(mask, raw))
        if not suffix:
            check(expected == bytes([255]) * 16, "full-width b")
    else:
        expected = bytearray()
        for i in range(128):
            value = int.from_bytes(mask[8 * i:8 * i + 8], "little")
            bit = (raw[i // 8] >> (i % 8)) & 1
            expected.extend(((value + bit) % Q).to_bytes(8, "little"))
    packet = Path(req).read_bytes()
    check(packet[32 + CX:32 + CX + ONLINE] == expected, "online input mask")
    check(not (Path("client" + suffix) / "pending").exists(), "client slot consumption")
    check(packet[:32] == j, "unexpected request slot id")
    cli.accept("verify-request", "setup", PK, "preq" + suffix, req)
    return packet


def main():
    cli = CLI(sys.argv[1], merged=False)
    cli.setup()

    # Independent offline slots, same key. Do not publish or log their contents.
    j = offline(cli, "")
    ledger(pending=(j,))
    cli.reject("reused client directory", "pre-client", "setup", PK, "client", "bad.preq",
               absent=("bad.preq",))
    cli.reject("duplicate pre-server", "pre-server", "setup", "a", "preq", "bad.prep",
               absent=("bad.prep",))
    cr, v = Path("preq").read_bytes(), Path("prep").read_bytes()
    for bad in (cr[:-1], cr + b"\x00", noncanonical(cr)):
        Path("bad.preq").write_bytes(bad)
        cli.reject("malformed c_r", "pre-server", "setup", "a", "bad.preq", "bad.prep",
                   absent=("bad.prep",))
    ledger(pending=(j,))
    j2 = offline(cli, "2")
    check(j != j2, "blinding repeated")
    ledger(pending=(j, j2))
    for length, reason in [(15, b"expected 16 bytes"), (17, b"oversized input")]:
        Path("bad.input").write_bytes(bytes(length))
        cli.reject("request input length", "request", "setup", PK, "client", "prep", "bad.input",
                   "bad.state", "bad.req", reason=reason, absent=("bad.state", "bad.req"))
        cli.reject("eval input length", "eval", "setup", "a", "bad.input", "bad.out",
                   reason=reason, absent=("bad.out",))

    # The joint-mask slot consists solely of c_r. Other layouts also bind
    # the fixed part of d_x without changing the slot identifier.
    fragments = () if JOINT else (CR, CR + HEAD, -1)
    for offset in fragments:
        Path("bad.preq").write_bytes(flip(cr, offset))
        cli.reject("same c_r with a different d prefix", "pre-server", "setup", "a",
                   "bad.preq", "bad.prep", reason=b"replayed c_r", absent=("bad.prep",))
    if not JOINT:
        for bad in (cr[:CR], noncanonical(cr, CR)):
            Path("bad.preq").write_bytes(bad)
            cli.reject("legacy or noncanonical prefix", "pre-server", "setup", "a",
                       "bad.preq", "bad.prep", reason=b"noncanonical ring payload",
                       absent=("bad.prep",))
    req = online(cli, "", j)
    for offset in fragments:
        Path("bad.preq").write_bytes(flip(cr, offset))
        cli.reject("modified d fragment", "verify-request", "setup", PK, "bad.preq", "req")
    if JOINT:
        Path("tampered.req").write_bytes(flip(req, 32 + CX))
        cli.reject("server accepted altered b", "blind-eval", "setup", "a",
                   "tampered.req", "bad.resp", absent=("bad.resp",))
    else:
        Path("noncanonical.req").write_bytes(noncanonical(req, 32 + CX))
        cli.reject("noncanonical online d", "verify-request", "setup", PK, "preq", "noncanonical.req")
    ledger(pending=(j, j2))

    # An offline tag binds the validated keys, both errors and both offline packets.
    pending = Path("a/slots") / j.hex() / "pending"
    check(pending.stat().st_size == SERVER_PENDING, "private pending size")
    boundaries = [RING, CR - RING] if JOINT else [CR, CR + HEAD]
    offsets_pending = [0, *boundaries, PREQ - 1, PREQ, PREQ + PREP,
                       PREQ + PREP + 4480, -33, -1]
    for file, offsets in [(Path("a/secret.bin"), [0, 128, -1]), (pending, offsets_pending)]:
        original = file.read_bytes()
        try:
            for offset in offsets:
                file.write_bytes(flip(original, offset))
                cli.reject("altered private input", "blind-eval", "setup", "a", "req",
                           "bad.resp", absent=("bad.resp",))
            if file == pending:
                file.write_bytes(original[:CR + PREP + 5856] if not JOINT else original[:-32])
                cli.reject("old pending length", "blind-eval", "setup", "a", "req",
                           "bad.resp", absent=("bad.resp",))
        finally:
            file.write_bytes(original)
    Path("bad.cache").write_bytes(bytes(32))
    cli.reject("truncated matrix file", "--public-file", "bad.cache", "blind-eval",
               "setup", "a", "req", "bad.resp", absent=("bad.resp",))
    ledger(pending=(j, j2))

    cli.reject("reused client slot", "request", "setup", PK, "client", "prep", "input",
               "bad.state", "bad.req", absent=("bad.state", "bad.req"))
    cli.reject("wrong setup", "verify-request", "other.setup", PK, "preq", "req")
    cli.reject("different server", "verify-request", "setup", OTHER, "preq", "req")
    key = Path(PK).read_bytes()
    Path("bad.pk").write_bytes(noncanonical(key, 96))
    cli.reject("public key coefficient", "verify-request", "setup", "bad.pk", "preq", "req")
    Path("bad.pk").write_bytes(flip(key, -1))
    cli.reject("public key commitment", "verify-request", "setup", "bad.pk", "preq", "req")
    cli.check_mutations(req, client=True)

    # Updating j to match a different c_r must still invalidate NIZK1.
    Path("bad.preq").write_bytes(flip(cr, 0))
    cli.reject("altered c_r", "verify-request", "setup", PK, "bad.preq", "req")
    cli.reject("swapped c_r", "verify-request", "setup", PK, "preq2", "req")
    Path("bad.req").write_bytes(j2 + req[32:])
    cli.reject("relabelled c_r", "verify-request", "setup", PK, "preq2", "bad.req")
    cli.reject("server accepted relabelled slot", "blind-eval", "setup", "a", "bad.req",
               "bad.resp", absent=("bad.resp",))
    Path("bad.req").write_bytes(flip(req, -1))
    cli.reject("server accepted bad proof", "blind-eval", "setup", "a", "bad.req",
               "bad.resp", absent=("bad.resp",))
    cli.reject("wrong server key", "blind-eval", "setup", "b", "req", "bad.resp",
               absent=("bad.resp",))
    check(not list(Path("b/slots").iterdir()), "wrong key consumed a slot")
    ledger(pending=(j, j2))
    print("PASS preprocessing, input lengths, public keys, setup and NIZK1", flush=True)

    cli.accept("blind-eval", "setup", "a", "req", "resp")
    ledger(pending=(j2,), used=(j,))
    cli.reject("replay", "blind-eval", "setup", "a", "req", "bad.resp",
               reason=b"replayed c_r", absent=("bad.resp",))
    cli.reject("reopened used slot", "pre-server", "setup", "a", "preq", "bad.prep",
               absent=("bad.prep",))
    ledger(pending=(j2,), used=(j,))
    cli.accept("verify", "setup", PK, "preq", "prep", "req", "resp")
    cli.accept("finalize", "setup", PK, "state", "req", "resp", "out")
    direct = cli.check_eval()
    cli.cross_check()
    cli.reject("verifier accepted bad request", "verify", "setup", PK, "preq", "prep", "bad.req", "resp")
    for bad in (v[:-1], v + b"\x00", noncanonical(v), flip(v, 0)):
        Path("bad.prep").write_bytes(bad)
        cli.reject("altered v", "verify", "setup", PK, "preq", "bad.prep", "req", "resp")
    cli.reject("swapped v", "verify", "setup", PK, "preq", "prep2", "req", "resp")
    resp = Path("resp").read_bytes()
    cli.check_mutations(resp, client=False)
    Path("bad.resp").write_bytes(flip(resp, -1))
    cli.reject("verifier accepted bad response", "verify", "setup", PK, "preq", "prep", "req", "bad.resp")
    state = Path("state").read_bytes()
    for data in (flip(state, 0), flip(state, 16), flip(state, len(state) // 2), flip(state, -1), state[:-1]):
        Path("bad.state").write_bytes(data)
        cli.bad_final("modified client state", "bad.state", "req", "resp")
    cli.bad_final("modified request", "state", "bad.req", "resp")
    print("PASS NIZK2, offline response binding, client state, replay and direct Eval", flush=True)

    # Same x and same key, fresh blinding. Both server processes use one ledger.
    online(cli, "2", j2)
    cli.bad_final("swapped state", "state2", "req", "resp")
    cli.bad_final("swapped response", "state2", "req2", "resp")
    cli.reject("swapped request and response", "verify", "setup", PK, "preq2", "prep2", "req2", "resp")
    winner = cli.race()
    ledger(used=(j, j2))
    cli.accept("verify", "setup", PK, "preq2", "prep2", "req2", winner)
    cli.accept("finalize", "setup", PK, "state2", "req2", winner, "out2")
    check(Path("out2").read_bytes() == direct, "reblinded Eval mismatch")
    print("PASS request binding, two-process replay race and reblinding")
    cli.finish()


if __name__ == "__main__":
    main()
