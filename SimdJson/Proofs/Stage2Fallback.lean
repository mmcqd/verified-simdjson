import SimdJson.Proofs.FbAsm.Exits

/-!
# `.Lfloat_exact_fallback` meets its contract (`FallbackRoutineStatement`)

Given the long division's contract (`FbRoundStatement`, `Fb/RoundSpec.lean`): the frame is
taken out of `Data.low`, the prologue saves the registers, `fa_front` runs the scan, the trim,
the `sci` checks and the build of `N` and `D` and applies the long division, and the routine
leaves through `.Lfb_emit` (`fa_ret_path`) or `.Lfb_fail` (`fa_fail_path`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber exactFallback)

theorem fa_to_faB (a : BitVec 64) (g sc N D T : Nat → BitVec 64) (g1 dg g2 : List (BitVec 8))
    (O : SepProp) :
    fbSavedCells a g ∗ ((fbSlotCells a sc ∗ ((a + 144#64) ↦ₛ g1) ∗ u64Buf (a + 160#64) 44 N ∗
      u64Buf (a + 512#64) 44 D ∗ u64Buf (a + 864#64) 44 T ∗ ((a + 1216#64) ↦ₛ dg) ∗
      ((a + 2000#64) ↦ₛ g2)) ∗ O) =
    faB a sc N D T dg (fbSavedCells a g ∗ ((a + 144#64) ↦ₛ g1) ∗ ((a + 2000#64) ↦ₛ g2) ∗ O) := by
  unfold faB; ac_rfl

/-- **`.Lfloat_exact_fallback` computes `exactFallback`**, given that its long division computes
    `bigRound`. -/
theorem fallback_routine (hRound : FbRoundStatement) : FallbackRoutineStatement := by
  intro base c entry cont σ d s r p hwf hcont hinv hpc hroom hp hx9 hret
  have hrun : s.status = .Running := by simpa using hinv.running
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  have hx0 : s.readReg64 .x0 = c.buf := by simpa using hinv.x0
  have hx1 : s.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size := by simpa using hinv.x1
  have hx7 : s.readReg64 .x7 = c.tables := by simpa using hinv.x7
  have hok := hinv.ok
  have hcap : σ.tape.size + 1 < c.tapeCap := by
    have := hwf.tape_has_room; have := hok.k_le; have := hok.k_pos
    have : σ.k ≤ c.indices.size := hok.k_le
    omega
  have halign := fa_align entry.sp hinv.sp_aligned
  have hsize : (inputOf c.input).bytes.size = c.input.size := rfl
  obtain ⟨f, sc, g1, N, D, T, dg, g2, hg1, hdg, hg2, hlow⟩ := fb_split_low d.low hinv.sized.low
  unfold Run
  show SepWP (stage2WordsProgram base) _ _ _ _
  rw [fb_live_split, hlow, fbFrame_eq _ _ _ _ _ _ _ _ _ hg1 hdg]
  unfold FbFrame
  rw [sepConj_assoc]
  refine fb_prologue base s (entry.sp - 432#64 - 2048#64) f _ hpc hrun (by rw [hsps, fa_sp_eq])
    halign ?_
  intro t0 hpc0 hrun0 hsp0 hregs0 hv0
  rw [fa_to_faB]
  refine fa_front hRound base (entry.sp - 432#64 - 2048#64) c.buf c.tables (inputOf c.input) p
    (faR0 base c entry d (fbSavedOf s) g1 g2) t0 sc N D T dg hdg
    (by rw [hsize]; exact hwf.size_lt_2GiB) (by rw [hsize]; have := hwf.input_no_wrap; omega)
    (by rw [hsize]; exact hp) hpc0 hrun0 hsp0 halign ((hregs0 .x0 (by simp)).trans hx0)
    (by rw [hsize]; exact (hregs0 .x1 (by simp)).trans hx1) ((hregs0 .x9 (by simp)).trans hx9)
    ((hregs0 .x7 (by simp)).trans hx7) ?_ ?_ ?_ ?_
  · intro i hi
    unfold faR0
    exact SepLoad8.right (SepLoad8.right (SepLoad8.right
      (fb_load_input base c entry d i (by rw [hsize] at hi; exact hi))))
  · intro k hk
    unfold faR0
    exact SepLoad64.right (SepLoad64.right (SepLoad64.right (fb_load_pow10 base c entry d k hk)))
  · intro w hw u sc' N' D' T' dg' hl' hpcu hku hx14
    rw [hw] at hret
    exact fa_ret_path w sc' N' D' T' g1 dg' g2 hcont hinv hroom hcap hret hg1 hl' hg2 hregs0 hv0
      hsp0 hku hpcu hx14
  · intro hw u sc' N' D' T' dg' hl' hpcu hku
    rw [hw] at hret
    have hr : r = none := hret
    subst hr
    exact fa_fail_path sc' N' D' T' g1 dg' g2 hinv hg1 hl' hg2 hregs0 hv0 hsp0 hku hpcu

end SimdJson.Stage2
