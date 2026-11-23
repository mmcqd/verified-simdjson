"""Generates `stage1_flatten_dense_spec` (the dense path, block `flatten_dense`)."""
from common import LABELS, N, fld, pc, fetch, have_fetch, pres_block

DENSE = LABELS["flatten_dense"]
# Layout of the block, relative to `flatten_dense`:
#   +0x00        1 instruction run by `wp_sym_steps`
#   +0x04        mov v.16b            (step_mov16b)
#   +0x08        movi v.4s, #8        (step_movi4s_8)
#   +0x0c + 0x24 * k   one 9-instruction group per mask byte k = 0..7:
#       +0x00, +0x04   symbolic (extract the byte, LUT address)
#       +0x08          ldp  (LUT)       step_lut_ldp
#       +0x0c, +0x10   add .4s          step_add4s
#       +0x14          stp  (output)    step_out_stp
#       +0x18, +0x1c   symbolic (advance x2, next byte)
#       +0x20          add .4s (advance the index vector); in the last group: `b flatten_done`
GROUP0 = DENSE + 0x0c
GROUP = 0x24
LAST = GROUP0 + GROUP * 7 + 0x20        # the final `b .Lflatten_done`

NAME = "stage1_flatten_dense_spec"
HEADER = r'''/-- Dense path (`base + Stage1Labels.flatten_dense` to `base + Stage1Labels.flatten_done`):
    the interleaved 8 KB LUT, correct for every `mask`. -/
theorem stage1_flatten_dense_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.flatten_dense)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 (BitVec.ofNat 32 baseIdx))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost s lutBase outBase mask baseIdx written cap arr) := by
'''


def dense_script(stop=None, trace=False):
    """Proof body. Debugging aids: `stop=k` ends with `trace_state; sorry` before byte `k`,
    `trace=True` ends with them after the last instruction."""
    L = []
    A = L.append
    A("  have hlen := bitsOfU64_length mask")
    A("  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask")
    A("  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask")
    A("  have e0 : outBase + BitVec.ofNat 64 (4 * written) =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl")
    for k in range(8):
        A(f"  have e{k+1} : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask {k})) +\n      BitVec.ofNat 64 (cntAt mask {k}) <<< 2 =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask {k+1})) :=\n    x2_step outBase written (preCnt mask {k}) (cntAt mask {k}) _ rfl")
    # instructions executed by `wp_sym_steps` (it looks their fetch facts up in the context)
    ints = [DENSE]
    for k in range(8):
        B = GROUP0 + GROUP * k
        ints += [B, B + 4, B + 0x18, B + 0x1c]
    ints.append(LAST)
    for o in ints:
        A(have_fetch(o))
    A("  wp_sym_steps 1")
    A(f"  refine step_mov16b (pc' := {pc(DENSE+8)}) {N} {N} ({fetch(DENSE+4)}) {N} (by pc4) ?_")
    A(f"  refine step_movi4s_8 (pc' := {pc(DENSE+0xc)}) {N} {N} ({fetch(DENSE+8)}) (by pc4) ?_")
    for k in range(8):
        if stop is not None and k == stop:
            A("  trace_state"); A("  sorry"); return "\n".join(L)
        B = GROUP0 + GROUP * k
        A(f"  -- byte {k}")
        A("  wp_sym_steps 2")
        A(f"  refine step_lut_ldp (pc' := {pc(B+0xc)}) (m := {fld('mask',k)}) {N} {N} ({fetch(B+8)})\n    {N} hm{k} (byteAt mask {k}).isLt (by pc4) ?_")
        A(f"  refine step_add4s (pc' := {pc(B+0x10)}) {N} {N} ({fetch(B+0xc)}) {N} {N} (by pc4) ?_")
        A(f"  refine step_add4s (pc' := {pc(B+0x14)}) {N} {N} ({fetch(B+0x10)}) {N} {N} (by pc4) ?_")
        A(f"  refine step_out_stp (pc' := {pc(B+0x18)}) (written + preCnt mask {k}) {N} {N} ({fetch(B+0x14)})\n    {N} {N} {N}\n    (by have := preCnt_mono mask (show {k} ≤ 8 by omega); omega) (by pc4) ?_")
        A(f"  intro mem{k}")
        if k < 7:
            A("  wp_sym_steps 2")
            A(f"  refine step_add4s (pc' := {pc(B+0x24)}) {N} {N} ({fetch(B+0x20)}) {N} {N} (by pc4) ?_")
        else:
            A("  wp_sym_steps 3")
    A(f"  refine SepWP.done {N} {N} ?_")
    if trace:
        A("  trace_state"); A("  sorry"); return "\n".join(L)
    A("  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩")
    A("  · simp only [add4s_splat32, ofNat32_add8]")
    for k in range(7, -1, -1):
        A("    refine FlatInv.dense_step ?_ (by omega)")
    A("    exact FlatInv.init arr written")
    A("  · rw [hlen]; wp_norm_lhs")
    A("  · unfold Stage1BPreserved")
    pres_block(L, {28: "hx28"}, {14: "hv14"})
    return "\n".join(L)


def theorem(**kw):
    return HEADER + dense_script(**kw) + "\n"
