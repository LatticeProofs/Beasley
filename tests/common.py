"""CLI, ledger and compact proof checks shared by both protocol suites."""

import hashlib
import os
import subprocess
from pathlib import Path

PROFILE = os.environ.get("QFRS_NIZK", "baseline")
BINDING = PROFILE in ("binding", "binding-only")
PK = "a/public.bin"
OTHER = "b/public.bin"
Q = 0xFFFFFFFF00000001
RING = 512 * 8
MAP = os.environ["QFRS_MAP"]
LAYOUT = os.environ.get("QFRS_LAYOUT", "original")
TUNED = os.environ.get("QFRS_TUNED", "0") == "1"
GKR = os.environ.get("QFRS_GKR", "separate")
GKR_INDEX = ("separate", "joint-gkr", "aligned").index(GKR)
JOINT = LAYOUT == "joint-mask"
PREFIX = {"original": b"", "packed": b"P20/", "joint-mask": b"P21/"}[LAYOUT]
DOMAIN = PREFIX + {"mds": b"BQFRS/MDS/", "shake96": b"BQFRS/", "hash-prg": b"BQFRS/HashPRG-v1/"}[MAP]
DEPTH = {"mds": 18, "shake96": 19, "hash-prg": 17 if LAYOUT == "original" else 16}[MAP]
BLOCK_ROUNDS = {16: 5, 17: 6, 18: 8, 19: 8}[DEPTH]
CX = 5 * RING
CR = (25 if LAYOUT == "original" else 6) * RING
DX = 16 if JOINT else 6 * RING
HEAD = 0 if JOINT else 5 * RING
ONLINE = 16 if JOINT else 1024
PREQ = CR + DX - ONLINE
PREP = 10 * RING
CLIENT_PENDING = {"original": 154_016, "packed": 73_760, "joint-mask": 47_792}[LAYOUT]
SERVER_PENDING = PREQ + PREP + 46_592 // 8 + 32
# Regression vectors independent of the witness arithmetic in scripts/bench.py.
# Each tuple is (baseline data rows, tuned k, tuned s, tuned data rows).
# Columns are separate, joint-gkr, aligned. Only m and the data rows are sent.
CLIENT_ROWS = {
    "hash-prg": {
        "original": ((8, 211, 12, 13), (8, 212, 12, 12), (7, 205, 12, 12)),
        "packed": ((7, 205, 12, 12), (7, 206, 12, 11), (7, 200, 12, 11)),
        "joint-mask": ((7, 197, 12, 12), (7, 198, 12, 11), (6, 192, 12, 11)),
    },
    "shake96": {
        "original": ((19, 306, 18, 19), (18, 296, 17, 19), (18, 303, 18, 18)),
        "packed": ((18, 298, 17, 19), (18, 301, 18, 18), (17, 295, 17, 18)),
        "joint-mask": ((18, 293, 17, 19), (17, 296, 17, 18), (17, 290, 17, 18)),
    },
    "mds": {
        "original": ((15, 278, 16, 17), (14, 282, 16, 16), (14, 275, 16, 16)),
        "packed": ((15, 269, 16, 17), (14, 272, 16, 16), (13, 280, 16, 15)),
        "joint-mask": ((14, 264, 15, 17), (14, 281, 16, 15), (13, 260, 15, 16)),
    },
}[MAP][LAYOUT][GKR_INDEX]
CLIENT_MESSAGES = {
    19: (1447, 1257, 1141), 18: (1406, 1235, 1127),
    17: (1271, 1118, 1037), 16: (1186, 1050, 985),
}[DEPTH][GKR_INDEX]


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
    check(len(cr) == CR, "incorrect c_r length")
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


def frontend_fields(front, depth, client, merged):
    """Return selected frontend word offsets in bytes, plus the carry position."""
    fields = []
    paired = client and GKR != "separate"
    # In a paired proof the carry precedes the SHAKE claim. R2 is unchanged.
    otp = front if paired or not client else front + 16 * (1 + 24 * (2 * BLOCK_ROUNDS + 26))
    pos = front
    if client:
        claim = front + 16 if paired else front
        fields.append(("SHAKE claim", claim))
        pos = claim + 16
        if not merged:
            fields.append(("masked Keccak GKR", pos))
        for layer in range(1, 25):
            j = layer if paired and layer <= depth else 0
            shared = min(BLOCK_ROUNDS, j - 1) if j and GKR == "aligned" else 0
            # Each of the first j rounds uses three words unless it is
            # aligned. The remaining chi-only rounds each have two words.
            starts = []
            for r in range(BLOCK_ROUNDS + 11):
                starts.append(pos)
                pos += 16 * (3 if shared <= r < j else 2)
            if merged:
                fields.append((f"chi {layer} first coefficient", starts[0]))
            fields.extend([
                (f"chi {layer} first pair", starts[0] + 16),
                (f"chi {layer} block boundary", starts[BLOCK_ROUNDS] + 16),
                (f"chi {layer} last coefficient", pos - 16),
                (f"chi {layer} cross", pos),
            ])
            pos += 4 * 16  # chi terminal d, ma, mb, mc
            if j:
                # The selector in round j is always cubic, including aligned mode.
                fields.append((f"tree selector {j} g2", starts[j - 1] + 32))
                fields.append((f"tree cross {j}", pos))
                if j == 1:
                    fields.append(("first joint tree mb", pos + 16))
                if j == depth:
                    fields.append(("last joint tree mc", pos + 32))
                pos += 3 * 16  # tree terminal d, mb, mc
    if not paired:
        check(pos == otp, "carry offset")
        pos += 16
        for layer in range(1, depth + 1):
            fields.append((f"tree selector B {layer}", pos + 16))
            fields.append((f"tree cross {layer}", pos + 16 * 2 * layer))
            pos += 16 * (2 * layer + 3)
        fields.extend([("masked tree GKR", otp + 16), ("tree terminal", pos - 16)])
    check(pos == front + 16 * (CLIENT_MESSAGES if client else (321 if BINDING else 358)), "frontend word count")
    return fields, otp, pos


def mutations(packet, *, client, merged):
    """Exercise each packet field. Fail on unexpected proof or frontier geometry."""
    if client:
        start = CX + CR + DX if merged else 32 + CX + ONLINE
        payload = [("C_x", 0), ("c_r", CX)] if merged else [("slot id", 0), ("C_x", 32)]
        coefficients = list(payload) if merged else [("C_x", 32)]
        if JOINT:
            # b is a byte string, not a ring coefficient. Cover all 16 bytes.
            payload.extend((f"b byte {i}", start - ONLINE + i) for i in range(ONLINE))
        elif merged:
            payload.extend([("d_x", CX + CR), ("d_x input", CX + CR + HEAD)])
            coefficients = list(payload)
        else:
            payload.extend([("d_x", 32 + CX), ("last online d byte", start - 1)])
        depth = carry = DEPTH
        rows_base, k_tuned, s_tuned, rows_tuned = CLIENT_ROWS
    else:
        start = PREP + RING if merged else RING
        payload = [("v", 0), ("u", PREP)] if merged else [("u", 0)]
        coefficients = list(payload)
        depth, carry = (16 if BINDING else 17), 18
        rows_base, k_tuned, s_tuned, rows_tuned = 5, 169, 12, 9

    # src/wire.rs transmits Z on t..2k, then m and the data rows.
    check(packet[start:start + 8] == b"BQFRS002", "unknown proof header")
    if PROFILE in ("binding", "pcs"):
        if client:
            k, s, t, data_rows = 154, 13, 33, 13
        else:
            k, s, t, data_rows = (120, 11, 33, 11) if BINDING else (131, 11, 33, 11)
    elif TUNED:
        k, s, t, data_rows = k_tuned, s_tuned, 50, rows_tuned
    else:
        k, s, t, data_rows = 349, 12, 84, rows_base
    front = start + 8 + 32 + 2 * 16
    frontend, otp, packing = frontend_fields(front, depth, client, merged)
    pcs = packing + 16 * 129
    z = pcs + 16 * (k + s)
    rows = z + 16 * (2 * k - t)
    nonce = rows + 16 * t * (data_rows + 1)
    count = nonce + 32 * t
    paths = int.from_bytes(packet[count:count + 8], "little")
    check(paths > 0 and count + 8 + 32 * paths + 32 == len(packet),
          "unexpected proof size or Merkle frontier")
    check(int.from_bytes(packet[otp:otp + 16], "little") >> 64 == 0, "carry framing")

    fields = payload + [
        ("magic", start), ("root", start + 8), ("fingerprint 0", start + 40),
        ("fingerprint 1", start + 56), ("masked carry", otp),
        ("packing u", packing), ("packing a", pcs - 16),
        ("PCS H", pcs), ("PCS Z", z), ("last Z value", rows - 1),
        ("PCS row", rows), ("last row entry", nonce - 1), ("PCS nonce", nonce),
        ("frontier count", count), ("frontier hash", count + 8), ("seal", -1),
    ]
    if not merged:
        fields += [("last fingerprint", front - 1), ("end of frontend", packing - 1)]
    fields.extend(frontend)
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
        if BINDING:
            self.accept("verify-key", "setup", PK)
            cert = Path(PK + ".cert").read_bytes()
            raw = Path(PK).read_bytes()
            check(len(raw) == 73856 and cert[:8] == b"BQFRS002", "key and certificate format")
            Path("copy").write_bytes(raw)
            self.reject("certificate required", "verify-key", "setup", "copy")
            for bad in (cert[:-1], flip(cert, 8), flip(cert, -1), Path(OTHER + ".cert").read_bytes()):
                Path("copy.cert").write_bytes(bad)
                self.reject("altered or unrelated certificate", "verify-key", "setup", "copy")
            Path("copy.cert").write_bytes(cert)
            for offset in (96, 61536, 61568, 65664, 69760):
                Path("copy").write_bytes(flip(raw, offset))
                self.reject("key not covered by certificate", "verify-key", "setup", "copy")
            Path("bad.pk.cert").write_bytes(cert)
            self.reject("setup mismatch", "verify-key", "other.setup", PK)
            print("PASS key certificate and setup checks", flush=True)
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

    def cross_check(self):
        """Optionally require a differently built verifier to reject both packets."""
        binary = os.environ.get("QFRS_CROSS_BIN")
        if not binary:
            return
        peer = CLI(binary, merged=self.merged)
        preq = () if self.merged else ("preq",)
        offline = () if self.merged else ("preq", "prep")
        peer.reject("foreign request", self.prefix + "verify-request", "setup", PK, *preq, "req")
        peer.reject("foreign transcript", self.prefix + "verify", "setup", PK, *offline,
                    "req", "resp")
        # Finalize reaches the response proof directly when the local state
        # domain matches (e.g. a change of PCS geometry only).
        peer.bad_final("foreign finalization", "state", "req", "resp")
        print("PASS cross-binary request, transcript and finalization rejection", flush=True)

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
        expected = (288 if self.merged else 295) - 2 * (19 - DEPTH)
        if JOINT:
            # All 16 bytes of b are covered. No offline d fragment or
            # ring-canonicality checks on b exist in this layout.
            expected += 11 if self.merged else 6
        if BINDING:
            # Eleven certificate cases; one fewer tree layer (two fields).
            expected += 11 - 2
        check(self.rejected == expected, f"{flow}: {self.rejected} rejections, expected {expected}")
        print(f"PASS {self.rejected} expected {flow} CLI rejections", flush=True)
