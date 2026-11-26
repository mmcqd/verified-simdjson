#!/usr/bin/env python3
"""EXPERIMENT, NOT VERIFIED: exe/simdjson with a driver that writes only the used part of the
string buffer.

    python3 scripts/exp_exe_trim.py          # writes build/exe/simdjson_trim

The proved executable writes the whole string buffer (3 * len + 64 bytes), most of which the
kernels never touched. This variant walks the tape once after Stage 2, finds the end of the
last string (the largest offset + 4 + length + 1 over all string words), and writes that many
bytes instead; the header's second word is that count. Same kernels, same tables; only the
driver differs. It exists to measure what the change would be worth (scripts/exe_bench.sh);
exe/simdjson and its proof are untouched.
"""
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_exe  # noqa: E402

ROOT = gen_exe.ROOT
OLD = """    add     x9, x20, x20, lsl #1
    add     x27, x9, #64                // string-buffer bytes: 3 * len + 64
"""
NEW = """    mov     x27, #0                     // string-buffer bytes used so far
    add     x10, x23, #8                // tape[1]
    add     x11, x23, x0, lsl #3
    sub     x11, x11, #8                // the final root word
    mov     x14, #'u'
    mov     x15, #'d'
.Lexe_walk:
    cmp     x10, x11
    b.hs    .Lexe_walked
    ldr     x12, [x10], #8
    lsr     x13, x12, #56
    cmp     x13, #'"'
    b.eq    .Lexe_walk_string
    cmp     x13, #'l'
    ccmp    x13, x14, #4, ne
    ccmp    x13, x15, #4, ne
    b.ne    .Lexe_walk
    add     x10, x10, #8                // a number: skip its value word
    b       .Lexe_walk
.Lexe_walk_string:
    and     x12, x12, #0x00ffffffffffffff
    ldr     w13, [x26, x12]             // the string's length
    add     x12, x12, x13
    add     x12, x12, #5                // offset + 4 + length + 1
    cmp     x12, x27
    csel    x27, x12, x27, hi
    b       .Lexe_walk
.Lexe_walked:
"""
OLD2 = """    mov     x1, x26
    mov     x2, x27
    bl      .Lexe_write_all
"""
NEW2 = """    cbz     x27, .Lexe_no_strings
    mov     x1, x26
    mov     x2, x27
    bl      .Lexe_write_all
.Lexe_no_strings:
"""


def main():
    assert gen_exe.DRIVER.count(OLD) == 1 and gen_exe.DRIVER.count(OLD2) == 1
    gen_exe.DRIVER = gen_exe.DRIVER.replace(OLD, NEW).replace(OLD2, NEW2)
    out = ROOT / "build/exe"
    out.mkdir(parents=True, exist_ok=True)
    sys.argv = ["gen_exe.py", "--out", str(out / "simdjson_trim.S")]
    gen_exe.main()
    subprocess.run(["clang", "-arch", "arm64", "-c", str(out / "simdjson_trim.S"), "-o", str(out / "simdjson_trim.o")], check=True)
    subprocess.run([sys.executable, str(ROOT / "scripts/mkelf.py"), str(out / "simdjson_trim.o"), str(out / "simdjson_trim")], check=True)


if __name__ == "__main__":
    main()
