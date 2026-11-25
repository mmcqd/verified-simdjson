#!/usr/bin/env python3
"""Wrap the assembled bytes of asm/simdjson.S in a static Linux AArch64 ELF executable.

    python3 scripts/mkelf.py build/exe/simdjson.o build/exe/simdjson

The object file is Mach-O (assembled on macOS with `clang -arch arm64 -c`); it must have one text
section and no relocations, so its bytes are position-independent machine code plus data, and a
symbol `_simdjson_rodata` on a page boundary where the tables start. The ELF file is written by
hand, with no linker:

    0x0000  ELF header (64 bytes), three program headers (56 bytes each), zero padding
    0x1000  the code (whole pages), then the tables (whole pages)

    PT_LOAD   r-x  the code pages     at TEXT_VADDR
    PT_LOAD   r--  the table pages    directly after
    PT_GNU_STACK rw-                  non-executable stack

There is no data segment: the program takes its work memory from the program break. There are
no section headers and no symbol table. The entry point is the first code byte (`_start`).
"""
import re
import struct
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_exe  # noqa: E402

TEXT_OFFSET = 0x1000


def text_bytes(obj):
    rel = subprocess.run(["otool", "-r", obj], check=True, capture_output=True, text=True).stdout
    for line in rel.splitlines():
        if "entries" in line and not line.strip().endswith("0 entries"):
            sys.exit("relocations in %s:\n%s" % (obj, rel))
    out = subprocess.run(["otool", "-t", obj], check=True, capture_output=True, text=True).stdout
    data = bytearray()
    for line in out.splitlines():
        if not re.match(r"^[0-9a-fA-F]{16}\s", line):
            continue
        for tok in line.split()[1:]:
            data += struct.pack("<I", int(tok, 16)) if len(tok) == 8 else bytes.fromhex(tok)
    return bytes(data)


def rodata_offset(obj):
    out = subprocess.run(["nm", obj], check=True, capture_output=True, text=True).stdout
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] == "_simdjson_rodata":
            return int(parts[0], 16)
    sys.exit("no _simdjson_rodata symbol in %s" % obj)


def main():
    obj, out = sys.argv[1], sys.argv[2]
    text = text_bytes(obj)
    split = rodata_offset(obj)
    assert split % 4096 == 0 and len(text) % 4096 == 0 and 0 < split < len(text)
    code, rodata = text[:split], text[split:]
    phnum = 3
    ehdr = struct.pack(
        "<4sBBBBB7xHHIQQQIHHHHHH",
        b"\x7fELF", 2, 1, 1, 0, 0,          # ELFCLASS64, little-endian, EV_CURRENT, System V ABI
        2, 183, 1,                           # ET_EXEC, EM_AARCH64, version
        gen_exe.TEXT_VADDR,                  # e_entry
        64, 0,                               # e_phoff, e_shoff
        0, 64, 56, phnum, 64, 0, 0)          # flags, ehsize, phentsize, phnum, shentsize, shnum, shstrndx
    assert len(ehdr) == 64
    def phdr(ptype, flags, offset, vaddr, filesz, memsz, align):
        return struct.pack("<IIQQQQQQ", ptype, flags, offset, vaddr, vaddr, filesz, memsz, align)
    phdrs = (phdr(1, 5, TEXT_OFFSET, gen_exe.TEXT_VADDR, len(code), len(code), 0x1000) +
             phdr(1, 4, TEXT_OFFSET + split, gen_exe.TEXT_VADDR + split, len(rodata), len(rodata), 0x1000) +
             phdr(0x6474e551, 6, 0, 0, 0, 0, 16))
    image = ehdr + phdrs
    image += b"\0" * (TEXT_OFFSET - len(image)) + text
    Path(out).write_bytes(image)
    Path(out).chmod(0o755)
    print("wrote %s: %d bytes (code %d bytes at 0x%x, tables %d bytes at 0x%x)" %
          (out, len(image), len(code), gen_exe.TEXT_VADDR, len(rodata), gen_exe.TEXT_VADDR + split))


if __name__ == "__main__":
    main()
