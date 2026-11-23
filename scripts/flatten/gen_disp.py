"""Generates `stage1_flatten_spec` (popcount + dispatch, block `stage1b`, then either path)."""
from common import LABELS, N, pc, fetch, have_fetch, pres_block

S1B = LABELS["stage1b"]
# Layout of the block, relative to `stage1b`:
#   +0x00   fmov d, x      step_fmov_d_x
#   +0x04   cnt .8b        step_cnt8b
#   +0x08   fmov x, d      step_fmov_x_d
#   +0x0c .. +0x14   3 symbolic instructions (SWAR `≤ 4` test, conditional branch to
#                    `flatten_dense`); falls through to `flatten_fast`
NSYM = 3

NAME = "stage1_flatten_spec"
HEADER = r'''/-- Full Stage 1B (`base + Stage1Labels.stage1b` to `base + Stage1Labels.flatten_done`):
    per-byte popcount, SWAR `≤ 4` dispatch, then the fast or the dense flatten path. -/
theorem stage1_flatten_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.stage1b)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 (BitVec.ofNat 32 baseIdx))
    (hv15 : s.readVReg128 15#5 = splat32 (BitVec.ofNat 32 (baseIdx + 32)))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost s lutBase outBase mask baseIdx written cap arr) := by
'''


def disp_script(trace=False):
    """Proof body. Debugging aid: `trace=True` ends with `trace_state; sorry` at the branch."""
    L = []; A = L.append
    for i in range(NSYM):
        A(have_fetch(S1B + 0xc + 4 * i))
    A(f"  refine step_fmov_d_x (pc' := {pc(S1B+4)}) (r := .gpr 10#5) {N} {N} ({fetch(S1B)}) rfl {N} (by pc4) ?_")
    A(f"  refine step_cnt8b (pc' := {pc(S1B+8)}) {N} {N} ({fetch(S1B+4)}) {N} (by pc4) ?_")
    A(f"  refine step_fmov_x_d (pc' := {pc(S1B+0xc)}) (r := .gpr 11#5) {N} {N} ({fetch(S1B+8)}) rfl {N} (by pc4) ?_")
    A("  simp only [trunc64_zext128]")
    A(f"  wp_sym_steps {NSYM}")
    if trace: A("  trace_state"); A("  sorry"); return "\n".join(L)
    A("  have hsw := swar_le4_check_iff (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1))\n    (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4))\n    (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))\n    (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _)")
    A("  refine SepWP.ite (State.pc_setPC _ _) (fun _ => ?_) (fun hc => ?_)")
    hy = {28: "hx28", 27: "hx27", 30: "hx30", 20: "hx20", 29: "hx29", 25: "hx25"}; vh = {14: "hv14", 15: "hv15"}
    A(f"  · refine SepWP.mono (stage1_flatten_dense_spec base lutBase outBase mask baseIdx written cap arr _\n      {N} {N} {N} {N} {N} hcap {N} {N}) ?_")
    A("    intro sf Pf _ _ hp")
    A("    refine FlattenPost.rebase ?_ hp")
    A("    unfold Stage1BPreserved")
    pres_block(L, hy, vh)
    A("  · have hz := hsw.symm.trans (Decidable.not_not.mp hc)")
    A("    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz")
    A("    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz")
    A("    have hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4 := by")
    A("      intro k")
    A("      match k with")
    for k in range(8): A(f"      | ⟨{k}, _⟩ => exact le4_of_cnt8 _ h{k}")
    A("      | ⟨n + 8, h⟩ => omega")
    A(f"    refine SepWP.mono (stage1_flatten_fast_spec base lutBase outBase mask baseIdx written cap arr _\n      {N} {N} hle {N} {N} {N} hcap {N} {N} {N} {N} {N} {N} {N}) ?_")
    A("    intro sf Pf _ _ hp")
    A("    refine FlattenPost.rebase ?_ hp")
    A("    unfold Stage1BPreserved")
    pres_block(L, hy, vh)
    return "\n".join(L)


def theorem(**kw):
    return HEADER + disp_script(**kw) + "\n"
