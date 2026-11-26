#!/usr/bin/env python3
"""Generate asm/simdjson.S: the whole JSON parser as ONE self-contained assembly file.

    python3 scripts/gen_exe.py [--tables build/tapespec/tables.bin] [--out asm/simdjson.S]

The file contains, in one text section and with no relocations:

  * `_start` and the I/O code of a static Linux AArch64 executable (read stdin, parse, write the
    result to stdout, exit);
  * a subroutine of the program, after the kernels (how much of the string buffer is in use);
  * the two kernels, copied verbatim from asm/stage1.S and asm/stage2.S (the sources the proofs
    are about) with their local labels prefixed so that the two can share a file;
  * Stage 1's 24,576-byte lookup table and Stage 2's 13,392-byte table block as data.

The tables start on a page boundary, so that `scripts/mkelf.py`, which wraps the assembled bytes
in an ELF file, can map the code read + execute and the tables read-only. Work memory is taken
from the program break at run time (see the comment at `_start`), so the file has no data
segment.
"""
import argparse
import re
import struct
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# ---- constants shared with mkelf.py ---------------------------------------------------------
TEXT_VADDR = 0x400000           # code (read + execute); the tables follow on the next page (read)
CHUNK = 1 << 20                 # the input buffer grows by this many bytes at a time
MAX_INPUT = (1 << 31) - 1       # largest input accepted: the kernels' own limit


def work_bytes(n):
    """Bytes of work area the program allocates for an input of `n` bytes (before rounding up to
    a page): 64 (the `extra` block, padding, the output header), the tape, the backslash bitmap,
    the index array and the string buffer."""
    return 64 + 16 * (n + 1) + 8 * ((n >> 6) + 2) + 4 * (n + 16) + (3 * n + 64)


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
//   stdin   a JSON text shorter than 2 GiB
//   stdout  if the text is JSON (RFC 8259) whose value simdjson::dom can represent:
//             [u64 nwords] [u64 nstr] [nwords tape words] [nstr string-buffer bytes]
//           (little-endian; nstr is the part of the string buffer in use, up to the end of its
//           last string; the tape format is described at the top of the Stage 2 kernel below);
//           otherwise nothing
//   exit    0 parsed; 1 not JSON; 2 input of 2 GiB or more; 3 read or write error;
//           4 the kernel refused memory
//
// Memory comes from the program break (`brk`), which starts page-aligned after the image:
//
//   x19           the input buffer: x22 bytes (a multiple of 1 MiB), of which the first x20 hold
//                 input; at least 64 readable bytes always follow the input
//   x21 = x19+x22 the work area, allocated once the length is known (len = x20):
//                   +0   `extra` block for the kernels: [bitmap address] [bs_start]
//                   +48  output header: [nwords] [nstr]
//                   +64  tape:             16 * (len + 1) bytes             (x23)
//                        backslash bitmap:  8 * (len / 64 + 2) bytes        (x24)
//                        index array:       4 * (len + 16) bytes            (x25)
//                        string buffer:     3 * len + 64 bytes              (x26)
//                 in total 23 * len + 8 * (len / 64) + 224 bytes, rounded up to a page.
//
// The stack is used only by the kernels (at most 2,480 bytes below the initial sp).
// ---------------------------------------------------------------------------------------------
    .text
    .p2align 4
    .globl _start
_start:
    mov     x0, #0
    mov     x8, #214                    // brk(0): the current program break
    svc     #0
    add     x19, x0, #4095
    and     x19, x19, #0xfffffffffffff000   // (already page-aligned on Linux)
    mov     x20, #0                     // input length
    mov     x22, #0                     // input buffer size
.Lexe_grow:                             // the buffer is full: 1 MiB more
    add     x22, x22, #256, lsl #12
    add     x0, x19, x22
    bl      .Lexe_brk
.Lexe_read:                             // here x20 + 64 < x22
    mov     x0, #0                      // fd 0
    add     x1, x19, x20
    sub     x2, x22, x20
    sub     x2, x2, #64                 // keep 64 bytes after the input
    mov     x8, #63                     // read
    svc     #0
    cmp     x0, #0
    b.lt    .Lexe_io_error
    b.eq    .Lexe_parse                 // end of input
    add     x20, x20, x0
    lsr     x9, x20, #31
    cbnz    x9, .Lexe_too_large         // 2 GiB or more
    add     x9, x20, #64
    cmp     x9, x22
    b.hs    .Lexe_grow
    b       .Lexe_read
.Lexe_parse:
    add     x21, x19, x22               // work area
    lsr     x28, x20, #6                // len / 64
    lsl     x9, x20, #4
    add     x9, x9, x20, lsl #2
    add     x9, x9, x20, lsl #1
    add     x9, x9, x20                 // 23 * len
    add     x9, x9, x28, lsl #3
    add     x9, x9, #224
    add     x9, x9, #4095
    and     x9, x9, #0xfffffffffffff000
    add     x0, x21, x9
    bl      .Lexe_brk
    add     x23, x21, #64               // tape
    add     x9, x20, #1
    add     x24, x23, x9, lsl #4        // backslash bitmap
    add     x9, x28, #2
    add     x25, x24, x9, lsl #3        // index array
    add     x9, x20, #16
    add     x26, x25, x9, lsl #2        // string buffer
    str     x24, [x21]                  // extra[0] = bitmap address
    mov     x0, x19
    mov     x1, x20
    mov     x2, x25
    adr     x3, .Lexe_lut
    mov     x4, x21
    bl      _simdjson_stage1_lut        // x0 = number of indices, or negative
    cmp     x0, #0
    b.lt    .Lexe_not_json
    mov     x3, x0
    mov     x0, x19
    mov     x1, x20
    mov     x2, x25
    mov     x4, x23
    mov     x5, x26
    mov     x6, x21
    adr     x7, .Lexe_tables
    bl      _simdjson_stage2            // x0 = number of tape words, or -1
    cmp     x0, #0
    b.lt    .Lexe_not_json
    bl      .Lexe_used                  // x27 = string-buffer bytes in use; x0 is kept
    stp     x0, x27, [x21, #48]         // header: [nwords] [nstr]; the tape follows it
    add     x1, x21, #48
    lsl     x2, x0, #3
    add     x2, x2, #16
    bl      .Lexe_write_all
    mov     x1, x26
    mov     x2, x27
    cbz     x27, .Lexe_done             // no strings: nothing more to write
    bl      .Lexe_write_all
.Lexe_done:
    mov     x0, #0
    b       .Lexe_exit
.Lexe_not_json:
    mov     x0, #1
    b       .Lexe_exit
.Lexe_too_large:
    mov     x0, #2
    b       .Lexe_exit
.Lexe_no_memory:
    mov     x0, #4
    b       .Lexe_exit
.Lexe_io_error:
    mov     x0, #3
.Lexe_exit:
    mov     x8, #94                     // exit_group
    svc     #0
    b       .Lexe_exit

// Set the program break to x0. Exits with status 4 if the kernel does not.
.Lexe_brk:
    mov     x9, x0
    mov     x8, #214                    // brk
    svc     #0                          // x0 = the break now
    cmp     x0, x9
    b.ne    .Lexe_no_memory
    ret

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

# Placed after Stage 2, so that no address before it depends on its length.
DRIVER_TAIL = r"""
// ---------------------------------------------------------------------------------------------
// How much of the string buffer is in use: x27 = the largest (offset + 4 + length + 1) over the
// string words of the tape, or 0 if there are none. Every string is [u32 length][bytes][0] at
// the offset its tape word holds, so this is where the last string ends.
//
//   in:  x0 = number of tape words, x23 = tape, x26 = string buffer
//   out: x27; x0 is preserved; x10-x15 are clobbered
//
// The walk goes over tape[1 .. nwords - 1), the words between the two root words. A word tagged
// 'l', 'u' or 'd' is a number and the next word is its value, which is skipped; every other word
// is one entry.
    .p2align 2
.Lexe_used:
    mov     x27, #0
    add     x10, x23, #8                // tape[1]
    add     x11, x23, x0, lsl #3
    sub     x11, x11, #8                // the final root word
    mov     x14, #'u'
    mov     x15, #'d'
.Lexe_walk:
    cmp     x10, x11
    b.hs    .Lexe_walked
    ldr     x12, [x10], #8
    lsr     x13, x12, #56               // the tag
    cmp     x13, #'"'
    b.eq    .Lexe_walk_string
    cmp     x13, #'l'
    ccmp    x13, x14, #4, ne
    ccmp    x13, x15, #4, ne
    b.ne    .Lexe_walk
    add     x10, x10, #8                // a number: skip its value word
    b       .Lexe_walk
.Lexe_walk_string:
    and     x12, x12, #0x00ffffffffffffff   // the string's offset
    ldr     w13, [x26, x12]             // its length
    add     x12, x12, x13
    add     x12, x12, #5                // offset + 4 + length + 1
    cmp     x12, x27
    csel    x27, x12, x27, hi
    b       .Lexe_walk
.Lexe_walked:
    ret
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tables", type=Path, default=ROOT / "build/tapespec/tables.bin")
    ap.add_argument("--out", type=Path, default=ROOT / "asm/simdjson.S")
    args = ap.parse_args()

    tables = args.tables.read_bytes()
    assert len(tables) == 13392, len(tables)

    out = []
    out.append("// verified-simdjson: the whole parser in one assembly file.\n"
               "//\n"
               "// GENERATED by scripts/gen_exe.py from asm/stage1.S, asm/stage2.S and the table generators;\n"
               "// edit those, not this file. Assemble with any AArch64 assembler; scripts/mkelf.py wraps the\n"
               "// resulting bytes (one text section, no relocations) in a static Linux ELF executable.\n\n")
    out.append(DRIVER)
    out.append("\n// =============================================================================================\n"
               "// Stage 1 (asm/stage1.S, verbatim; local labels prefixed `.Ls1_`)\n"
               "// =============================================================================================\n")
    out.append(kernel_source("asm/stage1.S", "s1"))
    out.append("\n// =============================================================================================\n"
               "// Stage 2 (asm/stage2.S, verbatim; local labels prefixed `.Ls2_`)\n"
               "// =============================================================================================\n")
    out.append(kernel_source("asm/stage2.S", "s2"))
    out.append(DRIVER_TAIL)
    out.append("\n// =============================================================================================\n"
               "// Tables: read-only data, starting on a page of their own so that the ELF file can map the\n"
               "// code read + execute and the tables read-only\n"
               "// =============================================================================================\n")
    out.append("    .p2align 12, 0\n    .globl _simdjson_rodata\n_simdjson_rodata:\n.Lexe_lut:                              // Stage 1 lookup table: 6,144 uint32\n")
    lut = stage1_lut()
    for i in range(0, len(lut), 8):
        out.append("    .long " + ", ".join("%d" % v for v in lut[i:i + 8]) + "\n")
    out.append("    .p2align 4\n.Lexe_tables:                           // Stage 2 table block: 13,392 bytes\n")
    quads = struct.unpack("<%dQ" % (len(tables) // 8), tables)
    for i in range(0, len(quads), 4):
        out.append("    .quad " + ", ".join("0x%016x" % v for v in quads[i:i + 4]) + "\n")
    out.append("    .p2align 12, 0\n.Lexe_end:\n")
    args.out.write_text("".join(out))
    print("wrote %s (%d lines)" % (args.out, "".join(out).count("\n")))


if __name__ == "__main__":
    main()
