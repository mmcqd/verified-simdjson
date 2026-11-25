#!/usr/bin/env python3
"""Generate asm/simdjson.S: the whole JSON parser as ONE self-contained assembly file.

    python3 scripts/gen_exe.py [--tables build/tapespec/tables.bin] [--out asm/simdjson.S]

The file contains, in one text section and with no relocations:

  * `_start` and the I/O code of a static Linux AArch64 executable (read stdin, parse, write the
    result to stdout, exit);
  * the two kernels, copied verbatim from asm/stage1.S and asm/stage2.S (the sources the proofs
    are about) with their local labels prefixed so that the two can share a file;
  * Stage 1's 24,576-byte lookup table and Stage 2's 13,392-byte table block as data.

`scripts/mkelf.py` wraps the assembled bytes in an ELF file. The memory layout constants below
are shared with it (it imports this module).
"""
import argparse
import re
import struct
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# ---- memory layout of the executable (shared with mkelf.py) -------------------------------
MAX_INPUT = 64 << 20            # largest input accepted, in bytes
TEXT_VADDR = 0x400000           # code and tables, read + execute
BSS_VADDR = 0x10000000          # work buffers, read + write, zero-filled by the loader


def _align(n, a=64):
    return (n + a - 1) // a * a


def layout():
    """Offsets of the work buffers inside the zero-filled segment, and its size."""
    off = {}
    cur = 0
    for name, size in [
        ("EXT", 16),                                   # Stage 1's `extra` block: bitmap address, bs_start
        ("PAD", 32),
        ("HDR", 16),                                   # output header; the tape follows it directly
        ("TAPE", 8 * (2 * MAX_INPUT + 2)),
        ("IDX", 4 * (MAX_INPUT + 16)),
        ("BITMAP", 8 * (MAX_INPUT // 64 + 2)),
        ("STRBUF", 3 * MAX_INPUT + 64),
        ("INPUT", MAX_INPUT + 64),
    ]:
        off[name] = cur
        cur = cur + size if name in ("EXT", "PAD", "HDR") else _align(cur + size)
    assert off["TAPE"] == off["HDR"] + 16
    return off, _align(cur, 4096)


def stage1_lut():
    """The table `simdjson_stage1_init_lut` (asm/stage1_lut.c) fills: 6,144 uint32."""
    lut = [0] * 6144
    for m in range(256):
        tmp = [b for b in range(8) if (m >> b) & 1] + [0] * 8
        for c in range(4):
            for j in range(4):
                lut[c * 1024 + m * 4 + j] = tmp[j] + c * 8
        for j in range(8):
            lut[4096 + m * 8 + j] = tmp[j]
    return lut


def kernel_source(path, prefix):
    """A kernel's source with its `.L` labels renamed `.L<prefix>_…`."""
    text = (ROOT / path).read_text()
    return re.sub(r"(?<![A-Za-z0-9_.])\.L([A-Za-z_])", r".L%s_\1" % prefix, text)


DRIVER = r"""
// ---------------------------------------------------------------------------------------------
// The program. Linux AArch64, no libc: the kernel enters at `_start`.
//
//   stdin   a JSON text of at most MAX_INPUT bytes
//   stdout  if the text is JSON (RFC 8259) whose value simdjson::dom can represent:
//             [u64 nwords] [u64 nstr] [nwords tape words] [nstr string-buffer bytes]
//           (little-endian; the tape format is described at the top of the Stage 2 kernel below);
//           otherwise nothing
//   exit    0 parsed; 1 not JSON; 2 input longer than MAX_INPUT; 3 read or write error
//
// Memory: the work buffers live in one zero-filled read-write segment at BSS_ADDR (see the
// layout constants above; scripts/mkelf.py builds the matching ELF file).
// Registers: x19 input buffer, x20 input length, x21 `extra` block, x22 output header,
//            x23 string-buffer byte count.
// ---------------------------------------------------------------------------------------------
.macro LI reg, val                      // load a 32-bit constant
    movz    \reg, #((\val) & 0xffff)
    movk    \reg, #(((\val) >> 16) & 0xffff), lsl #16
.endm

    .text
    .p2align 4
    .globl _start
_start:
    LI      x19, INPUT_ADDR
    mov     x20, #0
.Lexe_read:                             // read until end of input or one byte past the limit
    mov     x0, #0                      // fd 0
    add     x1, x19, x20
    LI      x2, MAX_INPUT + 1
    sub     x2, x2, x20
    mov     x8, #63                     // read
    svc     #0
    cmp     x0, #0
    b.lt    .Lexe_io_error
    b.eq    .Lexe_parse
    add     x20, x20, x0
    LI      x9, MAX_INPUT
    cmp     x20, x9
    b.ls    .Lexe_read
    mov     x0, #2                      // input too large
    b       .Lexe_exit
.Lexe_parse:
    LI      x21, EXT_ADDR
    LI      x9, BITMAP_ADDR
    str     x9, [x21]                   // extra[0] = backslash bitmap
    mov     x0, x19
    mov     x1, x20
    LI      x2, IDX_ADDR
    adr     x3, .Lexe_lut
    mov     x4, x21
    bl      _simdjson_stage1_lut        // x0 = number of indices, or negative
    cmp     x0, #0
    b.lt    .Lexe_not_json
    mov     x3, x0
    mov     x0, x19
    mov     x1, x20
    LI      x2, IDX_ADDR
    LI      x4, TAPE_ADDR
    LI      x5, STRBUF_ADDR
    mov     x6, x21
    adr     x7, .Lexe_tables
    bl      _simdjson_stage2            // x0 = number of tape words, or -1
    cmp     x0, #0
    b.lt    .Lexe_not_json
    LI      x22, HDR_ADDR
    add     x9, x20, x20, lsl #1
    add     x23, x9, #64                // string-buffer bytes: 3 * len + 64
    stp     x0, x23, [x22]              // header: [nwords] [nstr]; the tape follows it
    mov     x1, x22
    lsl     x2, x0, #3
    add     x2, x2, #16
    bl      .Lexe_write_all
    LI      x1, STRBUF_ADDR
    mov     x2, x23
    bl      .Lexe_write_all
    mov     x0, #0
    b       .Lexe_exit
.Lexe_not_json:
    mov     x0, #1
    b       .Lexe_exit
.Lexe_io_error:
    mov     x0, #3
.Lexe_exit:
    mov     x8, #94                     // exit_group
    svc     #0
    b       .Lexe_exit

// Write x2 bytes at x1 to stdout (x2 > 0). Exits with status 3 if a write fails.
.Lexe_write_all:
    mov     x0, #1                      // fd 1
    mov     x8, #64                     // write
    svc     #0                          // x0 = bytes written; x1, x2 are preserved
    cmp     x0, #0
    b.le    .Lexe_io_error
    add     x1, x1, x0
    subs    x2, x2, x0
    b.ne    .Lexe_write_all
    ret
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tables", type=Path, default=ROOT / "build/tapespec/tables.bin")
    ap.add_argument("--out", type=Path, default=ROOT / "asm/simdjson.S")
    args = ap.parse_args()

    off, bss_size = layout()
    assert BSS_VADDR + bss_size < 1 << 32, "addresses must fit the two-instruction LI macro"
    tables = args.tables.read_bytes()
    assert len(tables) == 13392, len(tables)

    out = []
    out.append("// verified-simdjson: the whole parser in one assembly file.\n"
               "//\n"
               "// GENERATED by scripts/gen_exe.py from asm/stage1.S, asm/stage2.S and the table generators;\n"
               "// edit those, not this file. Assemble with any AArch64 assembler; scripts/mkelf.py wraps the\n"
               "// resulting bytes (one text section, no relocations) in a static Linux ELF executable.\n\n")
    out.append("// ---- layout constants (scripts/gen_exe.py: layout) ----\n")
    out.append("    .equ MAX_INPUT, 0x%x\n" % MAX_INPUT)
    for name in ("EXT", "HDR", "TAPE", "IDX", "BITMAP", "STRBUF", "INPUT"):
        out.append("    .equ %s_ADDR, 0x%x\n" % (name, BSS_VADDR + off[name]))
    out.append(DRIVER)
    out.append("\n// =============================================================================================\n"
               "// Stage 1 (asm/stage1.S, verbatim; local labels prefixed `.Ls1_`)\n"
               "// =============================================================================================\n")
    out.append(kernel_source("asm/stage1.S", "s1"))
    out.append("\n// =============================================================================================\n"
               "// Stage 2 (asm/stage2.S, verbatim; local labels prefixed `.Ls2_`)\n"
               "// =============================================================================================\n")
    out.append(kernel_source("asm/stage2.S", "s2"))
    out.append("\n// =============================================================================================\n"
               "// Tables (read-only data in the text section)\n"
               "// =============================================================================================\n")
    out.append("    .p2align 6\n.Lexe_lut:                              // Stage 1 lookup table: 6,144 uint32\n")
    lut = stage1_lut()
    for i in range(0, len(lut), 8):
        out.append("    .long " + ", ".join("%d" % v for v in lut[i:i + 8]) + "\n")
    out.append("    .p2align 4\n.Lexe_tables:                           // Stage 2 table block: 13,392 bytes\n")
    quads = struct.unpack("<%dQ" % (len(tables) // 8), tables)
    for i in range(0, len(quads), 4):
        out.append("    .quad " + ", ".join("0x%016x" % v for v in quads[i:i + 4]) + "\n")
    out.append("    .p2align 4\n.Lexe_end:\n")
    args.out.write_text("".join(out))
    print("wrote %s (%d lines); zero-filled segment: %d MiB at 0x%x" %
          (args.out, "".join(out).count("\n"), bss_size >> 20, BSS_VADDR))


if __name__ == "__main__":
    main()
