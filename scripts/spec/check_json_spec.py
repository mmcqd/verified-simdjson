#!/usr/bin/env python3
"""Differential tests for the Stage 2 reference spec `SimdJson.Spec.parseJson`.

    python3 -I scripts/spec/check_json_spec.py suite DIR     # JSONTestSuite `test_parsing` dir
    python3 -I scripts/spec/check_json_spec.py fuzz [N] [SEED]
    python3 -I scripts/spec/check_json_spec.py kernel CAND suite DIR      # a Stage 2 lab candidate
    python3 -I scripts/spec/check_json_spec.py kernel CAND fuzz [N] [SEED]

Three parsers are run on every input:
  * the Lean spec (via `lake env lean --run scripts/spec/JsonSpecCheck.lean`),
  * Python's `json` module, restricted to RFC 8259 (exact oracle: accept/reject AND the value,
    with numbers compared as exact decimals and strings as UTF-8 bytes),
  * upstream simdjson (`build/simdjson_validate`; accept/reject only, and it is known to be
    stricter on number range and laxer on a leading BOM).

`kernel CAND ...` instead compares the Lean spec with a Stage 2 candidate from the speed lab
(`build/exp2/s2lab check LISTFILE CAND`, which runs the verified Stage 1 and then the candidate
and renders the candidate's tape): same accept/reject and the same value on every input.

`tape CAND suite DIR` / `tape CAND fuzz [N] [SEED]` tests the statement of the Stage 2 theorem
itself: the candidate's tape and string buffer are dumped (`s2lab dump`) and read back by the Lean
description of the output format (`SimdJson.Format.decodeTape`, driven by `scripts/spec/TapeFormatCheck.lean`); `decodeTape` of them must equal `parseJson` of the
input, exactly (numbers digit for digit), and the candidate must reject what the spec rejects.

`suite` additionally checks the suite's own expectations (`y_` must accept, `n_` must reject).
Exit status is non-zero on any disagreement between the spec and the exact oracle.
"""
import json
import os
import random
import subprocess
import sys
from decimal import Decimal, InvalidOperation

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
WORK = os.path.join(ROOT, "build", "spec_check")


# ---------------------------------------------------------------- exact oracle (Python json)

class Obj:
    def __init__(self, pairs):
        self.pairs = pairs


def _has_surrogate(s):
    return any(0xD800 <= ord(ch) <= 0xDFFF for ch in s)


def _canon(v):
    if v is None:
        return "n"
    if v is True:
        return "t"
    if v is False:
        return "f"
    if isinstance(v, Decimal):
        sign, digits, exp = v.as_tuple()
        m = int("".join(map(str, digits))) if digits else 0
        if m == 0:
            exp = 0
        else:
            while m % 10 == 0:
                m //= 10
                exp += 1
        return "#%s%de%d" % ("-" if sign else "+", m, exp)
    if isinstance(v, str):
        if _has_surrogate(v):
            raise ValueError("unpaired surrogate")
        return '"' + v.encode("utf-8").hex() + '"'
    if isinstance(v, list):
        return "[" + ",".join(_canon(x) for x in v) + "]"
    if isinstance(v, Obj):
        return "{" + ",".join(_canon(k) + ":" + _canon(x) for k, x in v.pairs) + "}"
    raise TypeError(type(v))


def _reject_constant(name):
    raise ValueError("NaN/Infinity are not JSON")


def oracle(data):
    """'R', or 'A <canon>', or None if this oracle cannot judge the input."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return "R"
    try:
        v = json.loads(text, parse_float=Decimal, parse_int=Decimal,
                       parse_constant=_reject_constant, object_pairs_hook=Obj, strict=True)
        return "A " + _canon(v)
    except (RecursionError, InvalidOperation, MemoryError):
        return None
    except ValueError:
        return "R"


# ---------------------------------------------------------------- running the other two parsers

def run_spec(listfile):
    out = subprocess.run(["lake", "env", "lean", "--run", "scripts/spec/JsonSpecCheck.lean", listfile],
                         cwd=ROOT, capture_output=True, timeout=1800)
    if out.returncode != 0:
        sys.exit("spec driver failed:\n" + out.stderr.decode(errors="replace")[-2000:])
    res = []
    for line in out.stdout.decode().split("\n")[:-1]:
        if line == "R":
            res.append("R")
        else:
            a, _depth, canon = line.split(" ", 2)
            assert a == "A", line[:80]
            res.append("A " + canon)
    return res


def run_simdjson(listfile):
    exe = os.path.join(ROOT, "build", "simdjson_validate")
    out = subprocess.run([exe, listfile], capture_output=True, timeout=600)
    return out.stdout.decode().split("\n")[:-1]


def compare_kernel(paths, cand):
    os.makedirs(WORK, exist_ok=True)
    listfile = os.path.join(WORK, "list.txt")
    with open(listfile, "w") as f:
        f.write("\n".join(paths) + "\n")
    spec = run_spec(listfile)
    out = subprocess.run([os.path.join(ROOT, "build", "exp2", "s2lab"), "check", listfile, cand],
                         capture_output=True, timeout=1800)
    if out.returncode != 0:
        sys.exit("s2lab failed (%d):\n%s" % (out.returncode, out.stderr.decode(errors="replace")[-2000:]))
    kern = out.stdout.decode(errors="replace").split("\n")[:-1]
    assert len(spec) == len(paths) == len(kern), (len(spec), len(paths), len(kern))
    fails = 0
    stats = {"accept": 0, "reject": 0, "not_rendered": 0}
    for i, p in enumerate(paths):
        s, k = spec[i], kern[i]
        stats["accept" if s[0] == "A" else "reject"] += 1
        if k == "S" and s[0] == "A":
            stats["not_rendered"] += 1
        elif k != s:
            fails += 1
            if fails <= 25:
                print("KERNEL MISMATCH %s\n  input  %r\n  spec   %s\n  kernel %s" %
                      (os.path.basename(p), open(p, "rb").read()[:160], s[:240], k[:240]))
    print("inputs: %d  %s" % (len(paths), stats))
    print("%s vs spec: %s" % (cand, "OK, identical on every input" if fails == 0 else "%d DISAGREEMENTS" % fails))
    return fails


def compare(paths, expected=None):
    os.makedirs(WORK, exist_ok=True)
    listfile = os.path.join(WORK, "list.txt")
    with open(listfile, "w") as f:
        f.write("\n".join(paths) + "\n")
    spec = run_spec(listfile)
    simd = run_simdjson(listfile)
    assert len(spec) == len(paths) == len(simd), (len(spec), len(paths), len(simd))
    fails = 0
    stats = {"accept": 0, "reject": 0, "oracle_skipped": 0, "simdjson_number_range": 0,
             "simdjson_bom": 0, "simdjson_other": 0}
    for i, p in enumerate(paths):
        data = open(p, "rb").read()
        s = spec[i]
        stats["accept" if s[0] == "A" else "reject"] += 1
        o = oracle(data)
        name = os.path.basename(p)
        if expected is not None and expected(name) is not None and s[0] != expected(name):
            fails += 1
            print("SUITE MISMATCH %s: spec %s, suite expects %s" % (name, s[0], expected(name)))
        if o is None:
            stats["oracle_skipped"] += 1
        elif o != s:
            fails += 1
            print("ORACLE MISMATCH %s\n  input  %r\n  spec   %s\n  oracle %s" % (name, data[:120], s[:200], o[:200]))
        j = simd[i]
        if j[0] != s[0]:
            if s[0] == "A" and ("NUMBER_ERROR" in j or "BIGINT_ERROR" in j):
                stats["simdjson_number_range"] += 1
            elif s[0] == "R" and data.startswith(b"\xef\xbb\xbf"):
                stats["simdjson_bom"] += 1
            else:
                stats["simdjson_other"] += 1
                print("SIMDJSON DIFFERS %s: spec %s, simdjson %s\n  input %r" % (name, s[:60], j[:60], data[:120]))
    print("inputs: %d  %s" % (len(paths), stats))
    print("spec vs exact oracle / suite: %s" % ("OK, no disagreement" if fails == 0 else "%d DISAGREEMENTS" % fails))
    return fails


# ---------------------------------------------------------------- fuzz corpus

WS = [b"", b"", b"", b" ", b"\n", b"\t", b"\r", b"  ", b" \n "]
ESCAPES = [b'\\"', b"\\\\", b"\\/", b"\\b", b"\\f", b"\\n", b"\\r", b"\\t"]
UNICODE_SAMPLES = ["é", "ß", "€", "中", "日本", "😀", "𝄞", "߿", "ࠀ", "￿", "\U00010000", "\U0010ffff"]


def gen_ws(r):
    return r.choice(WS)


def gen_string(r):
    parts = []
    for _ in range(r.choice([0, 0, 1, 1, 2, 3, 5, 9, 9, 30])):
        k = r.random()
        if k < 0.10:
            # a long plain stretch: the kernels copy between escapes in 16- and 32-byte steps
            parts.append(b"".join(r.choice([b"a", b"b", b" ", b"9", b"/"]) for _ in range(r.choice([15, 16, 17, 31, 32, 33, 63, 64, 65, 130]))))
        elif k < 0.45:
            c = r.choice("abcXYZ 019_-+.,:;{}[]/'")
            parts.append(c.encode())
        elif k < 0.60:
            parts.append(r.choice(ESCAPES))
        elif k < 0.75:
            cp = r.choice([r.randrange(0, 0xD800), r.randrange(0xE000, 0x10000), r.randrange(0, 0x80), 0, 0x7f])
            h = "%04x" % cp
            parts.append(b"\\u" + (h.upper() if r.random() < 0.5 else h).encode())
        elif k < 0.85:
            cp = r.randrange(0x10000, 0x110000) - 0x10000
            parts.append(("\\u%04x\\u%04X" % (0xD800 + (cp >> 10), 0xDC00 + (cp & 0x3FF))).encode())
        else:
            parts.append(r.choice(UNICODE_SAMPLES).encode("utf-8"))
    return b'"' + b"".join(parts) + b'"'


def gen_number(r):
    s = "-" if r.random() < 0.3 else ""
    s += r.choice(["0", "0", str(r.randrange(1, 10)), str(r.randrange(10, 100000)),
                   str(r.randrange(10**18, 10**22)), "9223372036854775807", "18446744073709551615",
                   # every digit count around the kernels' 8-byte and 16-byte boundaries
                   str(r.randrange(10**5, 10**9)), str(10 ** r.randrange(5, 18) + r.randrange(0, 10**5)),
                   str(10 ** r.randrange(6, 17) - 1 - r.randrange(0, 3))])
    if r.random() < 0.4:
        s += "." + "".join(r.choice("0123456789") for _ in range(r.choice([1, 2, 3, 5, 7, 8, 9, 14, 15, 16, 17, 18, 33])))
    if r.random() < 0.35:
        s += r.choice("eE") + r.choice(["", "+", "-"]) + str(r.choice([0, 1, 5, 12, 22, 300, 308, 400]))
        if r.random() < 0.2:
            s = s[:-1] + "0" + s[-1]
    return s.encode()


def gen_value(r, depth):
    k = r.random()
    if depth <= 0 or k < 0.40:
        return r.choice([gen_number, gen_number, gen_string, gen_string,
                         lambda r: b"true", lambda r: b"false", lambda r: b"null"])(r)
    n = r.choice([0, 0, 1, 1, 2, 3, 5])
    if k < 0.70:
        items = [gen_ws(r) + gen_value(r, depth - 1) + gen_ws(r) for _ in range(n)]
        return b"[" + (gen_ws(r) if n == 0 else b",".join(items)) + b"]"
    items = [gen_ws(r) + gen_string(r) + gen_ws(r) + b":" + gen_ws(r) + gen_value(r, depth - 1) + gen_ws(r)
             for _ in range(n)]
    return b"{" + (gen_ws(r) if n == 0 else b",".join(items)) + b"}"


ALPHABET = (b'{}[],:"\\' * 6 + b" \t\n\r" * 2 + b"0123456789" * 2 + b"-+.eE" * 3 + b"truefalsn" * 2 +
            b"u" * 4 + bytes([0, 1, 0x1f, 0x7f, 0x80, 0xbf, 0xc0, 0xc2, 0xe0, 0xed, 0xa0, 0xf0, 0xf4, 0xff]) +
            b"abAF/")


def mutate(r, data):
    data = bytearray(data)
    for _ in range(r.choice([1, 1, 1, 2, 3])):
        op = r.random()
        pos = r.randrange(len(data) + 1)
        if op < 0.30 and data:
            del data[min(pos, len(data) - 1)]
        elif op < 0.60:
            data.insert(pos, r.choice(ALPHABET))
        elif op < 0.85 and data:
            data[min(pos, len(data) - 1)] = r.choice(ALPHABET)
        elif op < 0.93:
            data = data[:pos]
        else:
            j = r.randrange(len(data) + 1)
            a, b = min(pos, j), max(pos, j)
            data[a:a] = data[a:b]
    return bytes(data)


def compare_tape(paths, cand):
    """The statement of the Stage 2 theorem, tested: decodeTape (kernel output) = parseJson (input)."""
    os.makedirs(WORK, exist_ok=True)
    out_dir = os.path.join(WORK, "tapes")
    os.makedirs(out_dir, exist_ok=True)
    for f in os.listdir(out_dir):
        os.unlink(os.path.join(out_dir, f))
    listfile = os.path.join(WORK, "list.txt")
    with open(listfile, "w") as f:
        f.write("\n".join(paths) + "\n")
    out = subprocess.run([os.path.join(ROOT, "build", "exp2", "s2lab"), "dump", listfile, cand, out_dir],
                         capture_output=True, timeout=1800)
    if out.returncode != 0:
        sys.exit("s2lab failed (%d):\n%s" % (out.returncode, out.stderr.decode(errors="replace")[-2000:]))
    verdicts = out.stdout.decode().split("\n")[:-1]
    assert len(verdicts) == len(paths), (len(verdicts), len(paths))
    tapelist = os.path.join(WORK, "tapelist.txt")
    with open(tapelist, "w") as f:
        for k, (p, v) in enumerate(zip(paths, verdicts)):
            assert " " not in p and v in ("A", "R"), (p, v)
            f.write("%s %s %s\n" % ((p, os.path.join(out_dir, "%d.tape" % k), os.path.join(out_dir, "%d.strbuf" % k))
                                    if v == "A" else (p, "-", "-")))
    res = subprocess.run(["lake", "env", "lean", "--run", "scripts/spec/TapeFormatCheck.lean", tapelist],
                         cwd=ROOT, capture_output=True, timeout=3600)
    if res.returncode != 0:
        sys.exit("tape driver failed:\n" + res.stderr.decode(errors="replace")[-2000:])
    lines = res.stdout.decode().split("\n")[:-1]
    assert len(lines) == len(paths), (len(lines), len(paths))
    fails = 0
    for p, v, line in zip(paths, verdicts, lines):
        if line != "OK":
            fails += 1
            if fails <= 25:
                print("TAPE %s: %s (kernel %s)\n  input %r" % (os.path.basename(p), line, v, open(p, "rb").read()[:160]))
    print("inputs: %d  accepted by the kernel: %d" % (len(paths), verdicts.count("A")))
    print("%s: decodeTape(kernel output) = parseJson(input): %s" %
          (cand, "OK on every input" if fails == 0 else "%d FAILURES" % fails))
    return fails


def fuzz(n, seed, cand=None, tape=False):
    r = random.Random(seed)
    d = os.path.join(WORK, "fuzz")
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d):
        os.unlink(os.path.join(d, f))
    paths = []
    for i in range(n):
        doc = gen_ws(r) + gen_value(r, r.choice([0, 1, 2, 3, 4, 6])) + gen_ws(r)
        if i % 3:
            doc = mutate(r, doc)
        p = os.path.join(d, "f%06d.json" % i)
        with open(p, "wb") as f:
            f.write(doc)
        paths.append(p)
    if tape:
        return compare_tape(paths, cand)
    return compare_kernel(paths, cand) if cand else compare(paths)


def main():
    if len(sys.argv) >= 4 and sys.argv[1] == "tape":
        cand, mode = sys.argv[2], sys.argv[3]
        if mode == "suite":
            d = sys.argv[4]
            return compare_tape(sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".json")), cand)
        if mode == "fuzz":
            n = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
            seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
            return fuzz(n, seed, cand, tape=True)
    if len(sys.argv) >= 4 and sys.argv[1] == "kernel":
        cand, mode = sys.argv[2], sys.argv[3]
        if mode == "suite":
            d = sys.argv[4]
            return compare_kernel(sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".json")), cand)
        if mode == "fuzz":
            n = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
            seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
            return fuzz(n, seed, cand)
    if len(sys.argv) >= 3 and sys.argv[1] == "suite":
        d = sys.argv[2]
        paths = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".json"))
        return compare(paths, expected=lambda name: {"y": "A", "n": "R"}.get(name[0]))
    if len(sys.argv) >= 2 and sys.argv[1] == "fuzz":
        n = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
        seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
        return fuzz(n, seed)
    sys.exit(__doc__)


if __name__ == "__main__":
    sys.exit(1 if main() else 0)
