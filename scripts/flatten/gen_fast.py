"""Generates `stage1_flatten_fast_spec` (the fast path, block `flatten_fast`)."""
from common import LABELS, N, fld, pc, fetch, have_fetch, pres_block

FAST = LABELS["flatten_fast"]
# Layout of the block, relative to `flatten_fast`:
#   +0x00 .. +0x20   9 symbolic instructions (SWAR prefix sums, byte extraction)
#   +0x24 .. +0x40   8 x ldr q (4-copy LUT)            step_lut_ldr
#   +0x44 .. +0x60   8 x add .4s                        step_add4s
#   +0x64 .. +0x9c   15 symbolic instructions (the eight output cursors)
#   +0xa0 .. +0xbc   8 x str q (output)                 step_out_str
#   +0xc0            1 symbolic instruction (advance x2); falls through to `flatten_done`
SYM_A = (FAST, 9)
LDR = FAST + 0x24
ADD = FAST + 0x44
SYM_B = (FAST + 0x64, 15)
STR = FAST + 0xa0
SYM_C = (FAST + 0xc0, 1)

NAME = "stage1_flatten_fast_spec"
HEADER = r'''/-- Fast path (`base + Stage1Labels.flatten_fast` to `base + Stage1Labels.flatten_done`):
    SWAR `MUL` prefix sums and the 4-copy LUT, correct when every byte of `mask` has at most
    4 set bits. -/
theorem stage1_flatten_fast_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.flatten_fast)
    (hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 (BitVec.ofNat 32 baseIdx))
    (hv15 : s.readVReg128 15#5 = splat32 (BitVec.ofNat 32 (baseIdx + 32)))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost s lutBase outBase mask baseIdx written cap arr) := by
'''


def idxtxt(c, k):
    b = f"(byteAt mask {k}).toNat * 4"
    return b if c == 0 else f"{1024*c} + {b}"


def fast_script(trace_at=None):
    """Proof body. Debugging aid: `trace_at='a'` / `'b'` ends with `trace_state; sorry` after
    the first / second run of symbolic instructions."""
    L = []; A = L.append
    A("  have hle' : ∀ k, k < 8 → cntAt mask k ≤ 4 := fun k hk => hle ⟨k, hk⟩")
    A("  have hlen := bitsOfU64_length mask")
    A("  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask")
    A("  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := prefix_fields mask hle'")
    A("  have b0 : lutBase + BitVec.ofNat 64 (4096 * 0) = lutBase := BitVec.add_zero _")
    for c in (1, 2, 3):
        A(f"  have b{c} : lutBase + BitVec.ofNat 64 (4096 * {c}) = lutBase + {4096*c}#64 := rfl")
    A("  have e0 : outBase + BitVec.ofNat 64 (4 * written) =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl")
    for k in range(1, 9):
        A(f"  have e{k} := x2_step0 outBase written (preCnt mask {k})")
    # instructions executed by `wp_sym_steps` (it looks their fetch facts up in the context)
    for start, n in (SYM_A, SYM_B, SYM_C):
        for o in range(start, start + 4 * n, 4):
            A(have_fetch(o))
    A(f"  wp_sym_steps {SYM_A[1]}")
    if trace_at == 'a': A("  trace_state"); A("  sorry"); return "\n".join(L)
    for k in range(8):
        c = k % 4; o = LDR + 4 * k
        A(f"  refine step_lut_ldr (pc' := {pc(o+4)}) (m := {fld('mask',k)}) (idx := {idxtxt(c,k)}) {c}\n    {N} {N} ({fetch(o)}) (by rw [b{c}]; wp_norm_lhs) {N} (by omega) hm{k} (byteAt mask {k}).isLt (by omega) (by pc4) ?_")
    for k in range(8):
        o = ADD + 4 * k
        A(f"  refine step_add4s (pc' := {pc(o+4)}) {N} {N} ({fetch(o)}) {N} {N} (by pc4) ?_")
    A(f"  wp_sym_steps {SYM_B[1]}")
    if trace_at == 'b': A("  trace_state"); A("  sorry"); return "\n".join(L)
    for k in range(8):
        o = STR + 4 * k
        A(f"  refine step_out_str (pc' := {pc(o+4)}) (written + preCnt mask {k}) {N} {N} ({fetch(o)})\n    {N} {N} (by have := preCnt_mono mask (show {k} ≤ 8 by omega); omega) (by pc4) ?_")
        A(f"  intro mem{k}")
    A(f"  wp_sym_steps {SYM_C[1]}")
    A(f"  refine SepWP.done {N} {N} ?_")
    A("  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩")
    for k in range(7, -1, -1):
        A(f"  · refine FlatInv.fast_step (c := {k%4}) ?_ (hle' {k} (by omega)) (by omega) (by omega) (by omega)" if k == 7 else f"    refine FlatInv.fast_step (c := {k%4}) ?_ (hle' {k} (by omega)) (by omega) (by omega) (by omega)")
    A("    exact FlatInv.init arr written")
    A("  · rw [hlen]; wp_norm_lhs")
    A("  · unfold Stage1BPreserved")
    pres_block(L, {28: "hx28", 27: "hx27", 30: "hx30", 20: "hx20", 29: "hx29"}, {14: "hv14", 15: "hv15"})
    return "\n".join(L)


def theorem(**kw):
    return HEADER + fast_script(**kw) + "\n"
