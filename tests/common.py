"""CLI, ledger and compact proof checks shared by both protocol suites."""

import hashlib
import os
import subprocess
from pathlib import Path

PK = "a/public.bin"
OTHER = "b/public.bin"
Q = 0xFFFFFFFF00000001
RING = 512 * 8
MDS = os.environ["QFRS_MAP"] == "mds"
DOMAIN = b"BQFRS/MDS/" if MDS else b"BQFRS/"


def check(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)


def flip(data, offset, mask=1):
    buf = bytearray(data)
    buf[offset] ^= mask
    return bytes(buf)


def noncanonical(data, offset=0):
    return data[:offset] + Q.to_bytes(8, "little") + data[offset + 8:]


def slot(cr):
    check(len(cr) == 25 * RING, "incorrect c_r length")
    return hashlib.sha256(DOMAIN + b"split-slot/v1" + Path(PK).read_bytes() + cr).digest()


def ledger(*, used=(), pending=()):
    root = Path("a/slots")
    expected = {j.hex(): "used" for j in used}
    expected.update({j.hex(): "pending" for j in pending})
    check(len(expected) == len(used) + len(pending), "duplicate slot in test")
    check({d.name for d in root.iterdir()} == set(expected), "unexpected server slot set")
    for name, marker in expected.items():
        d = root / name
        check(d.is_dir() and {p.name for p in d.iterdir()} == {marker}
              and (d / marker).is_file(), "incorrect slot state")
    check(not list(Path("b/slots").iterdir()), "wrong key consumed a slot")


def mutations(packet, *, client, merged):
    """Exercise each packet field. Fail on unexpected proof or frontier geometry."""
    if merged:
        start = (36 if client else 11) * RING
        payload = ([("C_x", 0), ("c_r", 5 * RING), ("d_x", 30 * RING),
                    ("d_x input", 35 * RING)] if client else [("v", 0), ("u", 10 * RING)])
        coefficients = payload
    else:
        start = 32 + 5 * RING + 1024 if client else RING
        payload = ([("slot id", 0), ("C_x", 32), ("d_x", 32 + 5 * RING),
                    ("last online d byte", start - 1)] if client else [("u", 0)])
        coefficients = [("C_x", 32)] if client else [("u", 0)]

    # src/wire.rs transmits Z on t..2k, then m and the data rows.
    check(packet[start:start + 8] == b"BQFRS002", "unknown proof header")
    depth, carry, nrow = ((18, 18, 18) if MDS else (19, 19, 22)) if client else (17, 18, 8)
    k, s, t = 349, 12, 84
    front = start + 8 + 32 + 2 * 16
    otp = front + (16 * (1 + 24 * 42) if client else 0)
    packing = otp + 16 * (1 + depth * (depth + 1) + 3 * depth)
    pcs = packing + 16 * 129
    z = pcs + 16 * (k + s)
    rows = z + 16 * (2 * k - t)
    nonce = rows + 16 * t * (nrow - 2)
    count = nonce + 32 * t
    paths = int.from_bytes(packet[count:count + 8], "little")
    check(paths > 0 and count + 8 + 32 * paths + 32 == len(packet),
          "unexpected proof size or Merkle frontier")
    check(int.from_bytes(packet[otp:otp + 16], "little") >> 64 == 0, "carry framing")

    fields = payload + [
        ("magic", start), ("root", start + 8), ("fingerprint 0", start + 40),
        ("fingerprint 1", start + 56), ("masked carry", otp),
        ("masked tree GKR", otp + 16), ("tree terminal", packing - 16),
        ("packing u", packing), ("packing a", pcs - 16),
        ("PCS H", pcs), ("PCS Z", z), ("last Z value", rows - 1),
        ("PCS row", rows), ("last row entry", nonce - 1), ("PCS nonce", nonce),
        ("frontier count", count), ("frontier hash", count + 8), ("seal", -1),
    ]
    if not merged:
        fields += [("last fingerprint", front - 1), ("end of frontend", packing - 1)]
    if client:
        fields.append(("SHAKE claim", front))
        # Every chi layer has 8 block and 11 wire pairs, then d, ma, mb, mc.
        if not merged:
            fields.append(("masked Keccak GKR", front + 16))
        for layer in range(24):
            for j in ((0, 1, 17, 37, 38) if merged else (1, 17, 37, 38)):
                fields.append((f"chi {layer} field {j}", front + 16 * (1 + 42 * layer + j)))
    pos = otp + 16
    for layer in range(1, depth + 1):
        fields.append((f"tree selector B {layer}", pos + 16))
        fields.append((f"tree cross {layer}", pos + 16 * 2 * layer))
        pos += 16 * (2 * layer + 3)
    check(pos == packing, "tree end")

    for name, offset in fields:
        yield name, flip(packet, offset), b""
    for name, offset in coefficients:
        yield name + " coefficient q", noncanonical(packet, offset), b""
    for i in range(2):
        yield (f"OTP high {i}", flip(packet, otp + 4 * i + carry // 8, 1 << (carry % 8)),
               b"oversized masked quotient")
    yield "OTP reserved", flip(packet, otp + 8), b"noncanonical quotient reply"
    yield "legacy header", packet[:start] + b"BQFRS001" + packet[start + 8:], b""
    yield "empty proof", packet[:start], b""
    yield "truncated", packet[:-1], b""
    yield "trailing", packet + bytes(1), b""
    yield "oversized", packet.ljust(400001, bytes(1)), b"oversized input"


class CLI:
    """Keep subprocess output private. Panics and signal deaths are failures."""

    def __init__(self, binary, *, merged):
        self.binary = binary
        self.merged = merged
        self.prefix = "merged-" if merged else ""
        self.rejected = 0

    def run(self, *args):
        return subprocess.run([self.binary, *args], stdin=subprocess.DEVNULL,
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)

    def accept(self, *args):
        check(self.run(*args).returncode == 0, "expected success: " + " ".join(args))

    def reject(self, label, *args, reason=b"", absent=()):
        result = self.run(*args)
        check(result.returncode == 1 and result.stderr.startswith(b"rejected: ")
              and reason in result.stderr, f"{label} (exit {result.returncode})")
        for name in absent:
            check(not Path(name).exists(), label + " created output " + name)
        self.rejected += 1
        return result.stderr

    def setup(self):
        self.accept("setup", "setup")
        self.accept("setup", "other.setup")
        self.accept("keygen", "setup", "a")
        self.accept("keygen", "setup", "b")
        check(Path(PK).read_bytes() != Path(OTHER).read_bytes(), "keys did not differ")
        Path("input").write_bytes(bytes(range(16)))
        ledger()

    def bad_final(self, label, state, req, resp, reason=b""):
        self.reject(label, self.prefix + "finalize", "setup", PK, state, req, resp, "bad.out",
                    reason=reason, absent=("bad.out",))

    def check_mutations(self, packet, *, client):
        for name, data, reason in mutations(packet, client=client, merged=self.merged):
            if client:
                Path("bad.req").write_bytes(data)
                offline = () if self.merged else ("preq",)
                self.reject("NIZK1 " + name, self.prefix + "verify-request", "setup", PK,
                            *offline, "bad.req", reason=reason)
            else:
                Path("bad.resp").write_bytes(data)
                self.bad_final("NIZK2 " + name, "state", "req", "bad.resp", reason)

    def check_eval(self):
        self.accept("eval", "setup", "a", "input", "direct")
        direct = Path("direct").read_bytes()
        check(len(direct) == 16 and Path("out").read_bytes() == direct, "direct Eval mismatch")
        return direct

    def race(self):
        """Compete for the same second slot and return the winning output path."""
        outputs = ["race0", "race1"]
        jobs = []
        try:
            for out in outputs:
                command = [self.binary, self.prefix + "blind-eval", "setup", "a", "req2", out]
                jobs.append(subprocess.Popen(command, stdin=subprocess.DEVNULL,
                                             stdout=subprocess.DEVNULL, stderr=subprocess.PIPE))
            errors = [job.communicate()[1] for job in jobs]
        finally:
            for job in jobs:
                if job.poll() is None:
                    job.kill()
                    job.wait()
        codes = [job.returncode for job in jobs]
        check(sorted(codes) == [0, 1], "race must have exactly one winner")
        winner, loser = codes.index(0), codes.index(1)
        check(errors[loser].strip() == b"rejected: replayed c_r"
              and not Path(outputs[loser]).exists(), "race loser must reject replay")
        self.rejected += 1
        return outputs[winner]

    def finish(self):
        flow = "merged" if self.merged else "split"
        expected = (288 if self.merged else 295) - (2 if MDS else 0)
        check(self.rejected == expected, f"{flow}: {self.rejected} rejections, expected {expected}")
        print(f"PASS {self.rejected} expected {flow} CLI rejections", flush=True)
