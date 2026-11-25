#!/usr/bin/env python3
"""Regenerate all 4 Stage 1B flatten site proofs and splice them into FlattenAsm.lean.

  regen.py                   rewrite SimdJson/Proofs/FlattenAsm.lean in place
  regen.py --check           only report whether the file is up to date (exit 1 if not)
  regen.py --print <target>  print one generated theorem to stdout
                             targets: nobs_dense | nobs_fast | nobs |
                                      bs_dense | bs_fast | bs |
                                      utf8_dense | utf8_fast | utf8 | drain

Spliced regions: the `gen_decodes stage1Tree stage1 [...]` line, and the block between
`/- BEGIN GENERATED FLATTEN SPECS -/` and `/- END GENERATED FLATTEN SPECS -/`.
"""
import re
import sys

import common
import gen_dense
import gen_disp
import gen_fast

BEGIN_DECODES = "/- BEGIN GENERATED DECODES -/"
END_DECODES = "/- END GENERATED DECODES -/"
BEGIN_MARKER = "/- BEGIN GENERATED FLATTEN SPECS -/"
END_MARKER = "/- END GENERATED FLATTEN SPECS -/"

TARGETS = [
    ("nobs_dense", lambda: gen_dense.theorem(common.SITES["nobs"])),
    ("nobs_fast",  lambda: gen_fast.theorem(common.SITES["nobs"])),
    ("nobs",       lambda: gen_disp.theorem(common.SITES["nobs"])),
    ("bs_dense",   lambda: gen_dense.theorem(common.SITES["bs"])),
    ("bs_fast",    lambda: gen_fast.theorem(common.SITES["bs"])),
    ("bs",         lambda: gen_disp.theorem(common.SITES["bs"])),
    ("utf8_dense", lambda: gen_dense.theorem(common.SITES["utf8"])),
    ("utf8_fast",  lambda: gen_fast.theorem(common.SITES["utf8"])),
    ("utf8",       lambda: gen_disp.theorem(common.SITES["utf8"])),
    ("drain",      lambda: gen_dense.theorem(common.SITES["drain"])),
]
TARGET_MAP = dict(TARGETS)


def decodes_block():
    S = common.SITES
    site_ranges = [
        [(S["nobs"]["disp_addr"], S["nobs"]["fast_addr"] + 0xc0),
         (S["nobs"]["dense_addr"], gen_dense.last_addr(S["nobs"]["dense_addr"], False, True))],
        [(S["utf8"]["disp_addr"], gen_dense.last_addr(S["utf8"]["dense_addr"], False, True))],
        [(S["bs"]["disp_addr"], S["bs"]["fast_addr"] + 0xc0),
         (S["bs"]["dense_addr"], gen_dense.last_addr(S["bs"]["dense_addr"], False, True))],
        [(S["drain"]["dense_addr"], gen_dense.last_addr(S["drain"]["dense_addr"], True, False))],
    ]
    lines = [BEGIN_DECODES]
    for rs in site_ranges:
        for a, b in rs:
            lines.append("set_option maxRecDepth 100000 in")
            lines.append(f"gen_decodes stage1Tree stage1 [0x{a:x} → 0x{b:x}]")
    lines.append(END_DECODES)
    return "\n".join(lines)


def all_theorems():
    return "\n".join(fn().rstrip("\n") for _, fn in TARGETS)


def regenerate(src):
    pat_dec = re.compile(
        re.escape(BEGIN_DECODES) + r".*?" + re.escape(END_DECODES),
        flags=re.S,
    )
    src, n = pat_dec.subn(decodes_block(), src)
    if n != 1:
        raise SystemExit(f"expected exactly one {BEGIN_DECODES} ... {END_DECODES} block")
    pat = re.compile(
        re.escape(BEGIN_MARKER) + r".*?" + re.escape(END_MARKER),
        flags=re.S,
    )
    replacement = f"{BEGIN_MARKER}\n\n{all_theorems()}\n\n{END_MARKER}"
    src, m = pat.subn(replacement, src)
    if m != 1:
        raise SystemExit(f"expected exactly one {BEGIN_MARKER} ... {END_MARKER} block")
    return src


def main():
    args = sys.argv[1:]
    if args[:1] == ["--print"] and len(args) == 2 and args[1] in TARGET_MAP:
        sys.stdout.write(TARGET_MAP[args[1]]())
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
