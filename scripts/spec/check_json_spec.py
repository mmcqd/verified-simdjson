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

`tape CAND suite DIR` / `tape CAND fuzz [N] [SEED]` / `tape CAND numfuzz [N] [SEED]` /
`tape CAND files FILE...` tests the statement of the Stage 2 theorem itself
(`SimdJson.Format.Stage2Correct`): the kernel's tape and string buffer are dumped and read back by
`SimdJson.Format.decodeTape` (driven by `scripts/spec/TapeFormatCheck.lean`). The kernel must
accept exactly when `(parseJson input).bind toDom` is `some v`, and then the tape must decode to
`v`. CAND `stage2` runs the promoted kernels asm/stage1.S + asm/stage2.S (`scripts/spec/tape_dump.cpp`);
other names are speed-lab candidates (`s2lab dump`). `numfuzz` generates number-focused documents
and also checks the Lean number conversion against Python's correctly rounded `float()`.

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
WORK = os.environ.get("SPEC_CHECK_WORK", os.path.join(ROOT, "build", "spec_check"))  # override to run several at once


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


DUMP_DIR = os.path.join(ROOT, "build", "tapespec")


def build_dump():
    """Build build/tapespec/tape_dump: the verified Stage 1 (asm/stage1.S) followed by Stage 2
    (asm/stage2.S), linked directly (see scripts/spec/tape_dump.cpp)."""
    os.makedirs(DUMP_DIR, exist_ok=True)
    cc = ["clang", "-arch", "arm64", "-mcpu=native"]
    steps = [cc + ["-c", "asm/stage1.S", "-o", os.path.join(DUMP_DIR, "stage1.o")],
             cc + ["-c", "asm/stage2.S", "-o", os.path.join(DUMP_DIR, "stage2.o")],
             cc + ["-O2", "-Iinclude", "-c", "asm/stage1_lut.c", "-o", os.path.join(DUMP_DIR, "lut.o")],
             ["clang++", "-arch", "arm64", "-mcpu=native", "-O2", "-std=c++20", "-Iinclude", "-Ibench/exp2",
              "scripts/spec/tape_dump.cpp"] + [os.path.join(DUMP_DIR, o) for o in ("stage1.o", "stage2.o", "lut.o")] +
             ["-o", os.path.join(DUMP_DIR, "tape_dump")]]
    for cmd in steps:
        subprocess.run(cmd, cwd=ROOT, check=True, timeout=600)
    return os.path.join(DUMP_DIR, "tape_dump")


def compare_tape(paths, cand, oracle_values=None):
    """The statement of the Stage 2 theorem, tested: the kernel accepts exactly when
    `(parseJson input).bind toDom` is `some v`, and then `decodeTape` of its output is `v`.

    CAND `stage2` is the promoted pipeline (asm/stage1.S + asm/stage2.S, via tape_dump); any other
    name is a speed-lab candidate dumped by `s2lab dump`. `oracle_values`, if given, holds for each
    input the value the Python oracle expects (rendered like the Lean driver), or None to skip."""
    os.makedirs(WORK, exist_ok=True)
    out_dir = os.path.join(WORK, "tapes")
    os.makedirs(out_dir, exist_ok=True)
    for f in os.listdir(out_dir):
        os.unlink(os.path.join(out_dir, f))
    listfile = os.path.join(WORK, "list.txt")
    with open(listfile, "w") as f:
        f.write("\n".join(paths) + "\n")
    if cand == "stage2":
        cmd = [build_dump(), listfile, out_dir]
    else:
        cmd = [os.path.join(ROOT, "build", "exp2", "s2lab"), "dump", listfile, cand, out_dir]
    out = subprocess.run(cmd, capture_output=True, timeout=1800)
    if out.returncode != 0:
        sys.exit("dump failed (%d):\n%s" % (out.returncode, out.stderr.decode(errors="replace")[-2000:]))
    verdicts = out.stdout.decode().split("\n")[:-1]
    assert len(verdicts) == len(paths), (len(verdicts), len(paths))
    if "X" in verdicts:
        print("WARNING: %d inputs not run (s2lab's stage1x reference mismatch, 'X'); counted as failures"
              % verdicts.count("X"))
    tapelist = os.path.join(WORK, "tapelist.txt")
    with open(tapelist, "w") as f:
        for k, (p, v) in enumerate(zip(paths, verdicts)):
            assert " " not in p and v in ("A", "R", "X"), (p, v)
            f.write("%s %s %s\n" % ((p, os.path.join(out_dir, "%d.tape" % k), os.path.join(out_dir, "%d.strbuf" % k))
                                    if v == "A" else (p, "-", "-")))
    lean = ["lake", "env", "lean", "--run", "scripts/spec/TapeFormatCheck.lean", tapelist]
    if oracle_values is not None:
        lean.append("show")
    res = subprocess.run(lean, cwd=ROOT, capture_output=True, timeout=3600)
    if res.returncode != 0:
        sys.exit("tape driver failed:\n" + res.stderr.decode(errors="replace")[-2000:])
    lines = res.stdout.decode().split("\n")[:-1]
    assert len(lines) == len(paths), (len(lines), len(paths))
    fails = 0
    counts = {}
    oracle_fails = 0
    failures = []
    for k, (p, v, line) in enumerate(zip(paths, verdicts, lines)):
        e = line.split(" ")[0]
        if v == "X":
            e = "NOT_RUN"
        counts[e] = counts.get(e, 0) + 1
        if e != "OK" or "EXECDIFF" in line:
            fails += 1
            failures.append("%s %s %s %r" % (p, v, line[:300], open(p, "rb").read()[:300]))
            if fails <= 40:
                print("TAPE %s: %s (kernel %s)\n  input %r" % (os.path.basename(p), line[:700], v, open(p, "rb").read()[:200]))
        if oracle_values is not None and oracle_values[k] is not None:
            got = line.split(" SPEC=", 1)[1]
            if got != oracle_values[k]:
                oracle_fails += 1
                if oracle_fails <= 25:
                    print("ORACLE %s: lean %s, python %s\n  input %r" % (os.path.basename(p), got[:200],
                                                                         oracle_values[k][:200], open(p, "rb").read()[:200]))
    with open(os.path.join(WORK, "failures.txt"), "w") as f:
        f.write("".join(x + "\n" for x in failures))
    print("inputs: %d  accepted by the kernel: %d  (all failures: %s)" %
          (len(paths), verdicts.count("A"), os.path.join(WORK, "failures.txt")))
    print("kernel vs (parseJson input).bind toDom: %s" % counts)
    if oracle_values is not None:
        checked = sum(1 for o in oracle_values if o is not None)
        print("Lean number rule vs Python oracle: %d checked, %s" %
              (checked, "all agree" if oracle_fails == 0 else "%d DISAGREE" % oracle_fails))
    print("%s: kernel output satisfies the statement: %s" %
          (cand, "OK on every input" if fails == 0 else "%d FAILURES" % fails))
    return fails + oracle_fails


# ---------------------------------------------------------------- number-focused fuzz (tape mode)

def _py_number(text):
    """What simdjson::dom makes of the number text, rendered like TapeFormatCheck (or 'none'),
    computed independently of the Lean spec: Python ints and Python's correctly rounded float()."""
    import struct
    if not any(c in text for c in ".eE"):
        v = int(text)
        if text.startswith("-"):
            return "l%d" % v if v >= -2**63 else None
        return "l%d" % v if v < 2**63 else ("u%d" % v if v < 2**64 else None)
    f = float(text)
    if f in (float("inf"), float("-inf")):
        return None
    return "d%x" % struct.unpack("<Q", struct.pack("<d", f))[0]


def _exact_decimal(m, k):
    """The exact decimal text of m * 2^k."""
    if k >= 0:
        return str(m << k)
    return "%de%d" % (m * 5 ** (-k), k)


def gen_number_text(r):
    import struct
    c = r.random()
    sign = "-" if r.random() < 0.4 else ""
    if c < 0.14:          # integers around +-2^63, 2^64 and 10^19..10^21
        base = r.choice([2**63, 2**63 - 1, 2**64, 2**64 - 1, 10**19, 10**20, 10**21, 2**63 + 2**62, 0, 1, 10**18])
        v = base + r.randrange(-3, 4)
        return sign + str(max(v, 0))
    if c < 0.20:          # random 19..21 digit integers
        return sign + str(r.randrange(10**18, 10**21))
    if c < 0.25:
        return r.choice(["-0", "-0.0", "0e0", "-0e0", "0.0", "0E+0", "-0.0e-0", "0e99999999999999999999",
                         "-0e-99999999999999999999", "0.000e400", "1e0", "10e0", "1.5e1", "1.0e1", "100e-2",
                         "-1.00e2", "0.1e1", "1E0", "123e0"])
    if c < 0.37:          # long mantissas, 17..800 digits
        nd = r.choice([17, 18, 19, 20, 21, 25, 40, 100, 300, 768, 769, 770, 800])
        digits = str(r.randrange(1, 10)) + "".join(r.choice("0123456789") for _ in range(nd - 1))
        dot = r.randrange(1, nd + 1)
        t = digits[:dot] + ("." + digits[dot:] if dot < nd else "")
        if r.random() < 0.5:
            t += "e%d" % r.randrange(-360 - nd, 330)
        return sign + t
    if c < 0.52:          # halfway (and near-halfway) between adjacent doubles, normal and subnormal
        if r.random() < 0.3:
            bits = r.randrange(1, 2**52)                       # subnormal
        else:
            bits = r.randrange(2**52, 0x7fefffffffffffff)
        if r.random() < 0.3:
            bits = bits & ~((1 << r.randrange(0, 40)) - 1)     # short mantissa: more ties near integers
        e = bits >> 52
        f = bits & (2**52 - 1)
        if e == 0:
            m, k = f, -1074
        else:
            m, k = f + 2**52, e - 1075
        t = _exact_decimal(2 * m + 1, k - 1)                   # the exact midpoint
        mode = r.random()
        if mode < 0.5:                                         # just above / just below the midpoint
            mant, ex = (t.split("e") + ["0"])[:2]
            t = "%de%d" % (int(mant) * 10**21 + (1 if mode < 0.25 else -1), int(ex) - 21)
        return sign + t
    if c < 0.62:          # subnormals and smallest normals, shortest form
        bits = r.choice([r.randrange(1, 2**52), r.randrange(2**52, 2**53), 1, 2, 2**52 - 1, 2**52])
        return sign + repr(struct.unpack("<d", struct.pack("<Q", bits))[0])
    if c < 0.70:          # around DBL_MAX and overflow
        return sign + r.choice([
            "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308", "1.797693134862315807e308",
            "1.7976931348623157081e308", "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791",
            "179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792",
            "1e308", "1e309", "2e308", "0.1e310", "10e307", "9.9999999999999999e308", "1e-400", "1e-324", "3e-324",
            "2.4703282292062327e-324", "2.4703282292062328e-324", "4.9406564584124654e-324", "2.2250738585072011e-308",
            "2.2250738585072014e-308", "2.225073858507201136057409796709131975934819546351645648e-308"])
    if c < 0.80:          # huge exponents, possibly with leading zeros
        nd = r.choice([3, 4, 5, 9, 15, 16, 17, 18, 19, 20, 21, 25])
        ex = str(r.randrange(10 ** (nd - 1), 10**nd))
        if r.random() < 0.2:
            ex = "0" * r.randrange(1, 25) + ex
        mant = r.choice(["0", "1", "9", "0.0001", "123.456", "1" + "0" * 30, "0.000000000000000000000000001"])
        return sign + mant + r.choice("eE") + r.choice(["", "+", "-"]) + ex
    # random decimals
    if r.random() < 0.5:
        x = struct.unpack("<d", struct.pack("<Q", r.randrange(0, 0x7ff0000000000000)))[0]
        return sign + repr(x)
    t = str(r.randrange(0, 10 ** r.randrange(1, 25)))
    if r.random() < 0.6:
        t += "." + str(r.randrange(0, 10 ** r.randrange(1, 25))).zfill(r.randrange(1, 25))
    if r.random() < 0.6:
        t += r.choice("eE") + r.choice(["", "+", "-"]) + str(r.randrange(0, 400))
    return sign + t


def numfuzz(n, seed, cand):
    r = random.Random(seed)
    d = os.path.join(WORK, "numfuzz")
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d):
        os.unlink(os.path.join(d, f))
    paths, expect = [], []
    for i in range(n):
        t = gen_number_text(r)
        v = _py_number(t)
        ctx = r.randrange(5)
        if ctx == 0:
            doc, exp = t, v
        elif ctx == 1:
            doc, exp = "[" + t + "]", None if v is None else "[" + v + "]"
        elif ctx == 2:
            doc, exp = '{"k":' + t + "}", None if v is None else '{"6b":' + v + "}"
        elif ctx == 3:
            doc, exp = "[1," + t + ',"s"]', None if v is None else '[l1,' + v + ',"73"]'
        else:
            doc, exp = '{"a":[' + t + "\n], \"b\" : " + t + " }", None if v is None else '{"61":[' + v + '],"62":' + v + "}"
        p = os.path.join(d, "n%06d.json" % i)
        with open(p, "w") as f:
            f.write(doc)
        paths.append(p)
        expect.append("none" if exp is None else exp)
    return compare_tape(paths, cand, oracle_values=expect)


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
        if mode == "numfuzz":
            n = int(sys.argv[4]) if len(sys.argv) > 4 else 5000
            seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
            return numfuzz(n, seed, cand)
        if mode == "files":
            return compare_tape([os.path.abspath(f) for f in sys.argv[4:]], cand)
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
