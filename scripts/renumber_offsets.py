#!/usr/bin/env python3
"""Shift literal code offsets in block-proof files after the code layout changed.

Usage:
  renumber_offsets.py --old OLD_Labels.lean --new NEW_Labels.lean [--apply] FILE.lean...

An offset inside block `[L_i, L_{i+1})` of the OLD layout is rewritten to
`new(L_i) + (offset - old(L_i))`. That is exact for every block whose size did not change;
blocks whose size changed are reported, because the instructions inside them moved
individually and their proofs need a human (or an agent) anyway. `nop` alignment padding
before a label (recorded in the labels file) is not counted as part of the preceding block.

Rewritten tokens (only these, so data constants are never touched):
  * `base + 0xNNN#64`            program-counter literals
  * `stage1_decode_0xNNN`        generated decode-equation names
  * `[0xA → 0xB, …]` on a `gen_decodes` line (ranges are inclusive)
  * `checkSize? = some N`        the word count

Hypothesis names that happen to embed an offset (`hf3b8`) are deliberately NOT renamed: they
cannot be told apart from index-style names (`hf10`), and a stale name is harmless.

Without --apply the script only prints what it would change (exit 1 if anything would).
"""
import argparse
import bisect
import re
import sys
from pathlib import Path


def parse_labels(path: Path) -> tuple[dict[str, int], int, dict[str, int]]:
    txt = path.read_text()
    labs = {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"^abbrev (\w+) : BitVec 64 := 0x([0-9a-f]+)#64", txt, re.M)}
    pads = {m.group(1): int(m.group(2))
            for m in re.finditer(r"^-- padding_before (\w+) (\d+)", txt, re.M)}
    m = re.search(r"^abbrev wordCount : Nat := (\d+)", txt, re.M)
    if not m or "code_end" not in labs:
        raise SystemExit(f"{path}: not a generated labels file")
    return labs, int(m.group(1)), pads


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--old", type=Path, required=True)
    ap.add_argument("--new", type=Path, required=True)
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("files", nargs="+", type=Path)
    args = ap.parse_args()

    old, old_n, old_pad = parse_labels(args.old)
    new, new_n, new_pad = parse_labels(args.new)
    gone = sorted(set(old) - set(new))
    if gone:
        raise SystemExit(f"labels removed from the new layout: {gone}; cannot renumber")

    starts = sorted((addr, name) for name, addr in old.items() if name != "code_end")
    addrs = [a for a, _ in starts]
    # several labels may share an address; any of them gives the same delta or we complain
    def block_of(off: int) -> tuple[str, int]:
        i = bisect.bisect_right(addrs, off) - 1
        if i < 0:
            raise SystemExit(f"offset 0x{off:x} precedes every label")
        return starts[i][1], starts[i][0]

    changed_blocks = []
    order = [name for _, name in starts] + ["code_end"]
    for a, b in zip(order, order[1:]):
        # alignment padding before the next label is not part of this block
        o = old[b] - old[a] - old_pad.get(b, 0)
        n = new[b] - new[a] - new_pad.get(b, 0)
        if o != n:
            changed_blocks.append((a, o, n))

    def shift(off: int, last_in_range: bool = False) -> int:
        if off == old["code_end"]:
            return new["code_end"]
        name, start = block_of(off)
        return new[name] + (off - start)

    touched_changed: dict[str, set[str]] = {}
    total = 0
    for path in args.files:
        src = path.read_text()
        count = 0

        def note(off: int) -> None:
            name, _ = block_of(off) if off != old["code_end"] else ("code_end", 0)
            if any(name == c[0] for c in changed_blocks):
                touched_changed.setdefault(str(path), set()).add(name)

        def sub_hex(m: re.Match) -> str:
            nonlocal count
            off = int(m.group(2), 16)
            if off > old["code_end"]:
                return m.group(0)
            note(off)
            n = shift(off)
            if n != off:
                count += 1
            return f"{m.group(1)}0x{n:x}{m.group(3)}"

        out = re.sub(r"(base \+ )0x([0-9a-f]+)(#64)", sub_hex, src)
        out = re.sub(r"(stage1_decode_)0x([0-9a-f]+)()", sub_hex, out)

        def sub_range_line(m: re.Match) -> str:
            return re.sub(r"()0x([0-9a-f]+)()", sub_hex, m.group(0))

        out = re.sub(r"^.*gen_decodes.*\[.*\].*$", sub_range_line, out, flags=re.M)

        def sub_size(m: re.Match) -> str:
            nonlocal count
            if int(m.group(2)) == old_n and new_n != old_n:
                count += 1
                return f"{m.group(1)}{new_n}"
            return m.group(0)

        out = re.sub(r"(checkSize\? = some )(\d+)", sub_size, out)

        if out != src:
            total += count
            print(f"{path}: {count} offsets {'rewritten' if args.apply else 'would change'}")
            if args.apply:
                path.write_text(out)

    for name, o, n in changed_blocks:
        print(f"block `{name}` changed size: {o} -> {n} bytes; its own proof needs repair")
    for f, names in sorted(touched_changed.items()):
        print(f"  {f} has offsets inside changed block(s): {', '.join(sorted(names))}")
    if total == 0:
        print("no offsets need renumbering")
    sys.exit(0 if (args.apply or total == 0) else 1)


if __name__ == "__main__":
    main()
