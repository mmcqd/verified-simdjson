import SimdJson.Proofs.NumGeneric.Frame
import SimdJson.Proofs.NumGeneric.Steps

/-!
# `.Lnum_generic`: the ways out of the routine's body

A *body state* `t` of the routine entered in state `s`: the frame is pushed (`sp = fp - 64`),
the six save slots hold `s`'s `x19`–`x23`, `x30` (memory `LiveMemory (ng_dW d s)`), and `t`
differs from `s` only in temporaries, `x19`–`x23` and `v0`–`v4`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords)

/-- The memory contents while the routine's frame is pushed. -/
def ng_dW (d : Data) (s : State) : Data :=
  { d with
    low := (ng_lowWith d.low (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 .x21)
      (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30)) }

theorem ng_align (sp : BitVec 64) (h : sp &&& 0xf#64 = 0#64) :
    (sp - 432#64 - 64#64) &&& 0xf#64 = 0#64 := by bv_decide

theorem ng_sp_eq (sp : BitVec 64) : sp - 432#64 - 64#64 + 64#64 = sp - 432#64 := by bv_omega

/-- `.Lng_fail`, from a body state. -/
theorem ng_fail_path {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hinv : InvExceptPC base c entry cont σ d s)
    (hpc : t.pc = base + 0x2160#64) (hrun : t.status = .Running)
    (hsp : t.sp = entry.sp - 432#64 - 64#64)
    (hregs : ∀ r : Reg, r ∉ ng_genWs → r ≠ .sp → t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :
    Run base c entry none t (LiveMemory base c entry (ng_dW d s)) := by
  have hL := hinv.sized.low
  have hx18 : s.readReg64 .x18 = entry.readReg64 .x18 := by simpa using hinv.x18
  unfold Run
  show SepWP (stage2WordsProgram base) _ _ _ _
  unfold ng_dW
  rw [ng_live_cells base c entry d d.low hL]
  refine ng_gen_epi_fail base t _ _ _ _ _ _ _ _ hpc hrun hsp (ng_align _ hinv.sp_aligned) ?_
  intro t' hpc' hrun' hsp' hregs' _ _ _ _ _ _ hv'
  rw [← ng_live_cells base c entry d d.low hL]
  exact fail_exit base c entry _ t' hpc' hrun' (by rw [hsp', ng_sp_eq]) hinv.sp_aligned
    ((hregs' .x18 (by simp)).trans ((hregs .x18 (by simp) (by simp)).trans hx18))
    (fun i h1 h2 => (hv' i).trans ((hv i (by omega)).trans (by simpa using hinv.vregs i h1 h2)))
    ⟨hinv.sized.str, ng_lowWith_length _ hL _ _ _ _ _ _, hinv.sized.gapA, hinv.sized.gapB⟩

/-- After an epilogue: every register but the temporaries is back to its value at entry. -/
theorem ng_regs_back {s t t' : State}
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22,
      .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r)
    (hregs' : ∀ r : Reg, r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] →
      t'.readReg64 r = t.readReg64 r)
    (h19 : t'.readReg64 .x19 = s.readReg64 .x19) (h20 : t'.readReg64 .x20 = s.readReg64 .x20)
    (h21 : t'.readReg64 .x21 = s.readReg64 .x21) (h22 : t'.readReg64 .x22 = s.readReg64 .x22)
    (h23 : t'.readReg64 .x23 = s.readReg64 .x23) (hsp : t'.sp = s.sp) :
    ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t'.readReg64 r = s.readReg64 r := by
  intro r hr
  by_cases e19 : r = .x19
  · subst e19; exact h19
  by_cases e20 : r = .x20
  · subst e20; exact h20
  by_cases e21 : r = .x21
  · subst e21; exact h21
  by_cases e22 : r = .x22
  · subst e22; exact h22
  by_cases e23 : r = .x23
  · subst e23; exact h23
  by_cases esp : r = .sp
  · subst esp; exact hsp
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  have m1 : r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨e19, e20, e21, e22, e23, hr.2.2.2.2.2.2.2.2, esp⟩
  have m2 : r ∉ [Reg.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.1, e19, e20, e21, e22, e23⟩
  rw [hregs' r m1]
  exact hregs r m2 esp

/-- `.Lng_ret` after the two tape words of `dn` are written: the caller's continuation. -/
theorem ng_push_path {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} {r : Option (Array UInt64 × Array UInt8)} (dn : DomNumber)
    (hinv : InvExceptPC base c entry cont σ d s) (hcont : AfterScalar cont)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hcap : σ.tape.size + 1 < c.tapeCap)
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30) (some (pushNumber σ dn)))
    (hpc : t.pc = base + 0x214c#64) (hrun : t.status = .Running)
    (hsp : t.sp = entry.sp - 432#64 - 64#64)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22,
      .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i)
    (h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2))) :
    SepWP (stage2WordsProgram base) (returnAddress entry) t
      (((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ (numberWords dn).1.toBitVec) ∗
        ((c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1))) ↦₆₄ (numberWords dn).2.toBitVec) ∗
        LiveTape2Rest base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1))
      (FinalPost c entry r) := by
  have hL := hinv.sized.low
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  rw [live_tape2_join base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1) (by omega) hcap]
  show SepWP _ _ _ (LiveMemory base c entry
    { (pushData d σ.tape.size (numberWords dn).1.toBitVec (numberWords dn).2.toBitVec) with
      low := (ng_lowWith d.low (s.readReg64 .x19) (s.readReg64 .x20)
        (s.readReg64 .x21) (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30)) }) _
  rw [ng_live_cells base c entry _ d.low hL]
  refine ng_gen_epi_ret base t _ _ _ _ _ _ _ _ hpc hrun hsp (ng_align _ hinv.sp_aligned) ?_
  intro t' hpc' hrun' hsp' hregs' h19' h20' h21' h22' h23' _ hv'
  rw [← ng_live_cells base c entry _ d.low hL]
  have hsp2 : t'.sp = s.sp := by rw [hsp', ng_sp_eq, hsps]
  have hinvL := ng_inv_low hinv _ (ng_lowWith_length d.low hL (s.readReg64 .x19) (s.readReg64 .x20)
    (s.readReg64 .x21) (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30))
  exact hret _ t' (ng_inv_push8 dn hcont hinvL hroom hrun' hsp2
    (ng_regs_back hregs hregs' h19' h20' h21' h22' h23' hsp2)
    (fun i hi => (hv' i).trans (hv i (by omega)))
    ((hregs' .x4 (by simp)).trans h4)) hpc'

open SimdJson.Model.Stage2 (elSlow exactFallback) in
/-- `.Lng_float` → `b .Leisel_lemire_fast`, from a body state. -/
theorem ng_el_path (hEl : ElRoutineStatement) {base : BitVec 64} {c : Call} {entry : State}
    {cont : Ctl} {σ : S} {d : Data} {s t : State} {r : Option (Array UInt64 × Array UInt8)}
    {p sig : Nat} {e : Int} {neg : Bool}
    (hwf : c.WellFormed) (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hp : p < c.input.size)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx11 : s.readReg64 .x11 = (if neg then 1#64 else 0#64))
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      ((elSlow (inputOf c.input) p neg sig e).map (fun bits => pushNumber σ (.double bits))))
    (hpc : t.pc = base + 0x2114#64) (hrun : t.status = .Running)
    (hsp : t.sp = entry.sp - 432#64 - 64#64)
    (hregs : ∀ r : Reg, r ∉ [Reg.x10, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22,
      .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i)
    (hsig : sig < 2 ^ 64) (h14 : t.readReg64 .x14 = BitVec.ofNat 64 sig)
    (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63) (h10 : t.readReg64 .x10 = BitVec.ofInt 64 e) :
    Run base c entry r t (LiveMemory base c entry (ng_dW d s)) := by
  have hL := hinv.sized.low
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  unfold Run
  show SepWP (stage2WordsProgram base) _ _ _ _
  unfold ng_dW
  rw [ng_live_cells base c entry d d.low hL]
  refine ng_gen_epi_el base t _ _ _ _ _ _ _ _ hpc hrun hsp (ng_align _ hinv.sp_aligned) ?_
  intro t' hpc' hrun' hsp' hregs' h19' h20' h21' h22' h23' h30' hv'
  rw [← ng_live_cells base c entry d d.low hL]
  have hsp2 : t'.sp = s.sp := by rw [hsp', ng_sp_eq, hsps]
  have hregs4 : ∀ r : Reg, r ∉ [Reg.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21,
      .x22, .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r := fun r hr hsp =>
    hregs r (fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) hsp
  have hb := ng_regs_back hregs4 hregs' h19' h20' h21' h22' h23' hsp2
  have hk : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t'.readReg64 r = s.readReg64 r := by
    intro r hr
    by_cases e4 : r = .x4
    · subst e4; exact (hregs' .x4 (by simp)).trans (hregs .x4 (by simp) (by simp))
    · refine hb r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
      exact ⟨e4, hr⟩
  have hinvL := ng_inv_low hinv _ (ng_lowWith_length d.low hL (s.readReg64 .x19) (s.readReg64 .x20)
    (s.readReg64 .x21) (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30))
  have hkeep := ng_inv_keep8 hcont hinvL hrun' hsp2 hk (fun i hi => (hv' i).trans (hv i (by omega)))
  exact hEl base c entry cont σ _ t' r p sig e neg hwf hcont hkeep hpc' hroom hp
    ((hregs' .x9 (by simp)).trans ((hregs .x9 (by simp) (by simp)).trans hx9)) hsig
    ((hregs' .x14 (by simp)).trans h14) he1 he2 ((hregs' .x10 (by simp)).trans h10)
    ((hregs' .x11 (by simp)).trans ((hregs .x11 (by simp) (by simp)).trans hx11))
    (by rw [h30']; exact hret)

open SimdJson.Model.Stage2 (elSlow exactFallback) in
/-- `.Lng_float_fallback` → `b .Lfloat_exact_fallback`, from a body state. -/
theorem ng_fb_path (hFb : FallbackRoutineStatement) {base : BitVec 64} {c : Call} {entry : State}
    {cont : Ctl} {σ : S} {d : Data} {s t : State} {r : Option (Array UInt64 × Array UInt8)}
    {p : Nat}
    (hwf : c.WellFormed) (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hp : p < c.input.size)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      ((exactFallback (inputOf c.input) p).map (fun bits => pushNumber σ (.double bits))))
    (hpc : t.pc = base + 0x2138#64) (hrun : t.status = .Running)
    (hsp : t.sp = entry.sp - 432#64 - 64#64)
    (hregs : ∀ r : Reg, r ∉ [Reg.x10, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22,
      .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :
    Run base c entry r t (LiveMemory base c entry (ng_dW d s)) := by
  have hL := hinv.sized.low
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  unfold Run
  show SepWP (stage2WordsProgram base) _ _ _ _
  unfold ng_dW
  rw [ng_live_cells base c entry d d.low hL]
  refine ng_gen_epi_fb base t _ _ _ _ _ _ _ _ hpc hrun hsp (ng_align _ hinv.sp_aligned) ?_
  intro t' hpc' hrun' hsp' hregs' h19' h20' h21' h22' h23' h30' hv'
  rw [← ng_live_cells base c entry d d.low hL]
  have hsp2 : t'.sp = s.sp := by rw [hsp', ng_sp_eq, hsps]
  have hregs4 : ∀ r : Reg, r ∉ [Reg.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21,
      .x22, .x23] → r ≠ .sp → t.readReg64 r = s.readReg64 r := fun r hr hsp =>
    hregs r (fun h => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) hsp
  have hb := ng_regs_back hregs4 hregs' h19' h20' h21' h22' h23' hsp2
  have hk : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t'.readReg64 r = s.readReg64 r := by
    intro r hr
    by_cases e4 : r = .x4
    · subst e4; exact (hregs' .x4 (by simp)).trans (hregs .x4 (by simp) (by simp))
    · refine hb r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
      exact ⟨e4, hr⟩
  have hinvL := ng_inv_low hinv _ (ng_lowWith_length d.low hL (s.readReg64 .x19) (s.readReg64 .x20)
    (s.readReg64 .x21) (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30))
  have hkeep := ng_inv_keep8 hcont hinvL hrun' hsp2 hk (fun i hi => (hv' i).trans (hv i (by omega)))
  exact hFb base c entry cont σ _ t' r p hwf hcont hkeep hpc' hroom hp
    ((hregs' .x9 (by simp)).trans ((hregs .x9 (by simp) (by simp)).trans hx9))
    (by rw [h30']; exact hret)

end SimdJson.Stage2
