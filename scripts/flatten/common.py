"""Shared helpers and site configurations for the Stage 1B (flatten) proof generators.

Code offsets are derived from `SimdJson/Generated/Stage1Labels.lean` so moving blocks
only requires regenerating `Stage1Labels.lean` and rerunning `regen.py`.
"""
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LABELS_FILE = REPO / "SimdJson/Generated/Stage1Labels.lean"
TARGET = REPO / "SimdJson/Proofs/FlattenAsm.lean"

REQUIRED_LABELS = (
    "nobs_flatten_fast",
    "nobs_flatten_done",
    "nobs_flatten_dense",
    "utf8_nobs_done",
    "utf8_flatten_gt8",
    "utf8_flatten_dense",
    "bs_flatten_done",
    "bs_flatten_dense",
    "drain_loop",
)


def load_labels(path=LABELS_FILE):
    txt = Path(path).read_text()
    labs = {m.group(1): int(m.group(2), 16)
            for m in re.finditer(r"^abbrev (\w+) : BitVec 64 := 0x([0-9a-f]+)#64", txt, re.M)}
    for need in REQUIRED_LABELS:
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


# Registers listed by each preservation predicate, in the exact order of its conjuncts
# (with `.sp` between GPRs and VRegs).
PRES_SPECS = {
    "Stage1BPreserved": (
        [0, 1, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
        [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31],
    ),
    "Utf8FlattenPreserved": (
        [0, 1, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
        [8, 9, 10, 11, 12, 13, 24, 25, 26, 27, 28, 29, 30, 31],
    ),
    "DrainPreserved": (
        [14, 16, 18, 19, 22, 24, 28],
        [12, 13, 14, 15],
    ),
}


def pres_block(L, pres_name, gh, vh):
    """Prove `pres_name`; `gh` / `vh` name hypotheses giving entry-state register values."""
    gprs, vregs = PRES_SPECS[pres_name]
    total = len(gprs) + 1 + len(vregs)
    L.append("    refine ⟨" + ", ".join(["?_"] * total) + "⟩")
    for r in gprs:
        L.append("    · rw [%s]; wp_norm_lhs" % gh[r] if r in gh else "    · wp_norm_lhs")
    L.append("    · wp_norm_lhs")
    for v in vregs:
        L.append("    · rw [%s]; wp_norm_lhs" % vh[v] if v in vh else "    · wp_norm_lhs")


# Configurations for all 4 flatten sites in the 3-mode + 4-slot ring kernel.
def build_sites():
    L = LABELS
    nobs_disp = L["nobs_flatten_fast"] - 0x30
    bs_fast = L["bs_flatten_done"] - 0xc4
    bs_disp = L["bs_flatten_done"] - 0xf4
    utf8_fast = L["utf8_flatten_gt8"] + 0x18
    drain_dense = L["drain_loop"] + 0xc
    drain_exit = L["drain_loop"] + 0x140
    return {
        "nobs": {
            "disp_addr": nobs_disp,
            "disp_pc": pc(nobs_disp),
            "fast_addr": L["nobs_flatten_fast"],
            "fast_pc": "base + Stage1Labels.nobs_flatten_fast",
            "dense_addr": L["nobs_flatten_dense"],
            "dense_pc": "base + Stage1Labels.nobs_flatten_dense",
            "exit_pc": "base + Stage1Labels.nobs_flatten_done",
            "disp_name": "nobs_flatten_spec",
            "fast_name": "nobs_flatten_fast_spec",
            "dense_name": "nobs_flatten_dense_spec",
            "mode": "swar9",
            "precomputed_prefix": False,
            "pres": "Stage1BPreserved",
        },
        "bs": {
            "disp_addr": bs_disp,
            "disp_pc": pc(bs_disp),
            "fast_addr": bs_fast,
            "fast_pc": pc(bs_fast),
            "dense_addr": L["bs_flatten_dense"],
            "dense_pc": "base + Stage1Labels.bs_flatten_dense",
            "exit_pc": "base + Stage1Labels.bs_flatten_done",
            "disp_name": "bs_flatten_spec",
            "fast_name": "bs_flatten_fast_spec",
            "dense_name": "bs_flatten_dense_spec",
            "mode": "swar9",
            "precomputed_prefix": False,
            "pres": "Stage1BPreserved",
        },
        "utf8": {
            "disp_addr": L["utf8_flatten_gt8"],
            "disp_pc": "base + Stage1Labels.utf8_flatten_gt8",
            "fast_addr": utf8_fast,
            "fast_pc": pc(utf8_fast),
            "dense_addr": L["utf8_flatten_dense"],
            "dense_pc": "base + Stage1Labels.utf8_flatten_dense",
            "exit_pc": "base + Stage1Labels.utf8_nobs_done",
            "disp_name": "utf8_flatten_gt8_spec",
            "fast_name": "utf8_flatten_fast_spec",
            "dense_name": "utf8_flatten_dense_spec",
            "mode": "utf8_gt8",
            "precomputed_prefix": True,
            "pres": "Utf8FlattenPreserved",
        },
        "drain": {
            "dense_addr": drain_dense,
            "dense_pc": pc(drain_dense),
            "exit_pc": pc(drain_exit),
            "dense_name": "drain_dense_spec",
            "has_cnt": True,
            "has_branch": False,
            "pres": "DrainPreserved",
        },
    }


SITES = build_sites()
