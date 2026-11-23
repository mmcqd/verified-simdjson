#!/usr/bin/env python3
"""Regenerate the three Stage 1B block proofs and splice them into FlattenAsm.lean.

  regen.py            rewrite SimdJson/Proofs/FlattenAsm.lean in place
  regen.py --check    only report whether the file is up to date (exit 1 if not)
  regen.py --print dense|fast|disp    print one generated theorem to stdout

Spliced regions: the `gen_decodes stage1Tree stage1 [...]` line, and each of the three
theorems from its doc comment to the end of its proof (the last indented line before the
next top-level declaration).
"""
import re
import sys

import common
import gen_dense
import gen_disp
import gen_fast

GENS = {"dense": gen_dense, "fast": gen_fast, "disp": gen_disp}


def decodes_line():
    L = common.LABELS
    return ("gen_decodes stage1Tree stage1 "
            f"[0x{L['stage1b']:x} → 0x{gen_fast.SYM_C[0]:x}, "
            f"0x{L['flatten_dense']:x} → 0x{gen_dense.LAST:x}]")


def splice(src, mod):
    lines = src.split("\n")
    decl = [i for i, l in enumerate(lines) if l.startswith(f"theorem {mod.NAME} ")]
    if len(decl) != 1:
        raise SystemExit(f"expected exactly one `theorem {mod.NAME}`, found {len(decl)}")
    start = decl[0]
    # include the doc comment directly above the theorem
    j = start - 1
    while j >= 0 and not lines[j].startswith("/--") and lines[j].strip() and lines[j][0] == " ":
        j -= 1
    if j >= 0 and lines[j].startswith("/--"):
        start = j
    # the proof ends at the last non-blank line before the next column-0 line
    end = decl[0] + 1
    while end < len(lines) and (not lines[end] or lines[end][0] == " "):
        end += 1
    while not lines[end - 1].strip():
        end -= 1
    return "\n".join(lines[:start] + mod.theorem().rstrip("\n").split("\n") + lines[end:])


def regenerate(src):
    src, n = re.subn(r"^gen_decodes stage1Tree stage1 \[.*\]$", decodes_line(), src, flags=re.M)
    if n != 1:
        raise SystemExit("expected exactly one `gen_decodes stage1Tree stage1 [...]` line")
    for mod in GENS.values():
        src = splice(src, mod)
    return src


def main():
    args = sys.argv[1:]
    if args[:1] == ["--print"] and len(args) == 2 and args[1] in GENS:
        sys.stdout.write(GENS[args[1]].theorem())
        return
    if args not in ([], ["--check"]):
        raise SystemExit(__doc__)
    old = common.TARGET.read_text()
    new = regenerate(old)
    if new == old:
        print(f"{common.TARGET.relative_to(common.REPO)}: up to date")
        return
    if args:
        print(f"{common.TARGET.relative_to(common.REPO)}: differs from the generator output")
        sys.exit(1)
    common.TARGET.write_text(new)
    print(f"{common.TARGET.relative_to(common.REPO)}: rewritten")


if __name__ == "__main__":
    main()
