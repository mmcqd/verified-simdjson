"""Shared helpers for the Stage 1B (flatten) proof generators.

Code offsets are never hard-coded: every pc is `label + delta`, with the label addresses
read from `SimdJson/Generated/Stage1Labels.lean`.
"""
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LABELS_FILE = REPO / "SimdJson/Generated/Stage1Labels.lean"
TARGET = REPO / "SimdJson/Proofs/FlattenAsm.lean"


def load_labels(path=LABELS_FILE):
    txt = Path(path).read_text()
    labs = {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"^abbrev (\w+) : BitVec 64 := 0x([0-9a-f]+)#64", txt, re.M)}
    for need in ("stage1b", "flatten_fast", "flatten_done", "flatten_dense"):
        if need not in labs:
            raise SystemExit(f"{path}: label {need} missing")
    return labs


LABELS = load_labels()

# Discharger for the register / pc side conditions of the hand-written step lemmas.
N = "(by wp_norm_lhs)"


def pc(o):
    """A program-counter literal, in the spelling `renumber_offsets.py` understands."""
    return f"base + 0x{o:x}#64"


def fetch(o):
    """Proof of `(stage1WordsProgram base).fetch (base + 0x…#64) = some _`."""
    return f"stage1_fetch base stage1_decode_0x{o:x}"


def have_fetch(o):
    """Put a fetch fact into the context, where `wp_sym_steps` finds it."""
    return f"  have hf_{o:x} := {fetch(o)}"


def fld(x, k):
    """Byte `k` of the 64-bit word `x`, as the machine code computes it."""
    if k == 0:
        return f"{x} &&& 255#64"
    if k == 7:
        return f"{x} >>> 56"
    return f"{x} >>> {8 * k} &&& 255#64"


# Registers listed by `Stage1BPreserved`, in the order of its conjuncts.
GPRS = [0, 1, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
VREGS = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]


def pres_block(L, gh, vh):
    """Prove `Stage1BPreserved`; `gh` / `vh` name the hypotheses that give the value of a
    GPR / vector register in the entry state (needed where the block rewrote the register)."""
    L.append("    refine ⟨" + ", ".join(["?_"] * 32) + "⟩")
    for r in GPRS:
        L.append("    · rw [%s]; wp_norm_lhs" % gh[r] if r in gh else "    · wp_norm_lhs")
    L.append("    · wp_norm_lhs")
    for v in VREGS:
        L.append("    · rw [%s]; wp_norm_lhs" % vh[v] if v in vh else "    · wp_norm_lhs")
