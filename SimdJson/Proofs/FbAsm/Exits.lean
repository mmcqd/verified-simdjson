import SimdJson.Proofs.FbAsm.Front

/-!
# Exact fallback assembly: the two ways out of the routine

From `.Lfb_emit` (`0x2570`) with the double's bits in `x14`: the two tape words, the restores,
`ret`, then the caller's continuation for `pushNumber`. From `.Lfb_fail` (`0x25a8`): the restores
and `.Lfail`. In both, `Data.low` is the frame as the routine leaves it.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords)

/-- The rest of memory while the routine runs, beside `faB`: saved registers, the two unused
    pieces of the frame, and everything outside it. -/
def faR0 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (g : Nat → BitVec 64)
    (g1 g2 : List (BitVec 8)) : SepProp :=
  fbSavedCells (entry.sp - 432#64 - 2048#64) g ∗ (((entry.sp - 432#64 - 2048#64) + 144#64) ↦ₛ g1) ∗
    (((entry.sp - 432#64 - 2048#64) + 2000#64) ↦ₛ g2) ∗ fbOuter base c entry d

theorem fa_align (sp : BitVec 64) (h : sp &&& 0xf#64 = 0#64) :
    (sp - 432#64 - 2048#64) &&& 0xf#64 = 0#64 := by bv_decide

theorem fa_sp_eq (sp : BitVec 64) : sp - 432#64 - 2048#64 + 2048#64 = sp - 432#64 := by bv_omega

/-- After the epilogue: every register but the temporaries is back to its value at entry. -/
theorem fa_regs_back {s t0 u t' : State}
    (hpro : ∀ r : Reg, r ≠ .sp → t0.readReg64 r = s.readReg64 r) (hk : Keeps faWs t0 u)
    (hemit : ∀ r : Reg, r ∉ [Reg.x4, .x10, .x9, .x13, .x19, .x20, .x21, .x22, .x23, .x24, .x25,
      .x26, .x27, .x28, .x29, .x30, .sp] → t'.readReg64 r = u.readReg64 r)
    (hres : FbRestored t' (fbSavedOf s)) (hsp : t'.sp = s.sp) :
    ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t'.readReg64 r = s.readReg64 r := by
  intro r hr
  by_cases hm : r ∈ [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨_, _, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, _⟩ := hres
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact r19 | exact r20 | exact r21 | exact r22 | exact r23 | exact r24 | exact r25 | exact r26 | exact r27 | exact r28 | exact r29
  by_cases hs : r = .sp
  · subst hs; exact hsp
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr hm
  obtain ⟨n4, n9, n10, n11, n12, n13, n14, n15, n30⟩ := hr
  obtain ⟨n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29⟩ := hm
  rw [hemit r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact
    ⟨n4, n10, n9, n13, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n29, n30, hs⟩),
    hk.2.2.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact
    ⟨n10, n11, n12, n14, n15, n19, n20, n21, n22, n23, n24, n25, n26, n27, n28, n30⟩)]
  exact hpro r hs

/-- **`.Lfb_emit`** with result `w`: the caller's continuation for `pushNumber σ (.double w)`. -/
theorem fa_ret_path {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t0 u : State} {r : Option (Array UInt64 × Array UInt8)} (w : UInt64)
    (sc' N' D' T' : Nat → BitVec 64) (g1 dg' g2 : List (BitVec 8))
    (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hcap : σ.tape.size + 1 < c.tapeCap)
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      (some (pushNumber σ (.double w))))
    (hg1 : g1.length = 16) (hdg : dg'.length = 784) (hg2 : g2.length = 48)
    (hpro : ∀ r : Reg, r ≠ .sp → t0.readReg64 r = s.readReg64 r)
    (hvpro : ∀ i, t0.readVReg128 i = s.readVReg128 i) (hsp0 : t0.sp = entry.sp - 432#64 - 2048#64)
    (hk : Keeps faWs t0 u) (hpc : u.pc = base + 0x2570#64) (hx14 : u.readReg64 .x14 = w.toBitVec) :
    SepWP (stage2WordsProgram base) (returnAddress entry) u
      (faB (entry.sp - 432#64 - 2048#64) sc' N' D' T' dg' (faR0 base c entry d (fbSavedOf s) g1 g2))
      (FinalPost c entry r) := by
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  have halign := fa_align entry.sp hinv.sp_aligned
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    simpa using hinv.x4
  have h4u : u.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    rw [hk.2.2.1 .x4 (by simp), hpro .x4 (by simp), hx4]
  have ha : c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) =
      c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  generalize hA : entry.sp - 432#64 - 2048#64 = a at halign hsp0
  unfold faR0
  rw [hA, fb_outer_split base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hcap, ha]
  rw [show faB a sc' N' D' T' dg' (fbSavedCells a (fbSavedOf s) ∗ ((a + 144#64) ↦ₛ g1) ∗
      ((a + 2000#64) ↦ₛ g2) ∗ ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ d.tape σ.tape.size) ∗
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ d.tape (σ.tape.size + 1)) ∗
      fbOuter2 base c entry d σ.tape.size (σ.tape.size + 1)) =
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ d.tape σ.tape.size) ∗
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ d.tape (σ.tape.size + 1)) ∗
      fbSavedCells a (fbSavedOf s) ∗ (fbSlotCells a sc' ∗ ((a + 144#64) ↦ₛ g1) ∗
        u64Buf (a + 160#64) 44 N' ∗ u64Buf (a + 512#64) 44 D' ∗ u64Buf (a + 864#64) 44 T' ∗
        ((a + 1216#64) ↦ₛ dg') ∗ ((a + 2000#64) ↦ₛ g2) ∗ fbOuter2 base c entry d σ.tape.size (σ.tape.size + 1))
      from by unfold faB; ac_rfl]
  refine fb_emit_ret base u a _ w.toBitVec _ _ (fbSavedOf s) _ hpc hk.1 (hk.2.1.trans hsp0)
    halign h4u hx14 ?_
  intro t' hpc' hrun' hsp' hregs' h4' hres hv'
  rw [show ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ 0x6400000000000000#64) ∗
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ w.toBitVec) ∗
      fbSavedCells a (fbSavedOf s) ∗ (fbSlotCells a sc' ∗ ((a + 144#64) ↦ₛ g1) ∗
        u64Buf (a + 160#64) 44 N' ∗ u64Buf (a + 512#64) 44 D' ∗ u64Buf (a + 864#64) 44 T' ∗
        ((a + 1216#64) ↦ₛ dg') ∗ ((a + 2000#64) ↦ₛ g2) ∗ fbOuter2 base c entry d σ.tape.size (σ.tape.size + 1)) =
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ 0x6400000000000000#64) ∗
      ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ w.toBitVec) ∗
      (FbFrame a (fbSavedOf s) sc' g1 N' D' T' dg' g2 ∗ fbOuter2 base c entry d σ.tape.size (σ.tape.size + 1))
      from by unfold FbFrame; ac_rfl]
  rw [← fbFrame_eq a _ _ _ _ _ _ _ _ hg1 hdg, ← ha, ← hA,
    fb_join base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hcap]
  have hsp2 : t'.sp = s.sp := by rw [hsp', hsps, ← hA, fa_sp_eq]
  have hL := fbLow_length (fbSavedOf s) sc' g1 N' D' T' dg' g2 hg1 hdg hg2
  have hinvP := inv_push (.double w) hcont hinv hroom hrun' hsp2
    (fa_regs_back hpro hk hregs' hres hsp2)
    (fun i _ => (hv' i).trans ((hk.2.2.2 i).trans (hvpro i)))
    (by rw [h4', BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega)
  exact hret _ t' (fb_inv_low hinvP _ hL) hpc'

/-- **`.Lfb_fail`**: the routine rejects. -/
theorem fa_fail_path {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t0 u : State} (sc' N' D' T' : Nat → BitVec 64) (g1 dg' g2 : List (BitVec 8))
    (hinv : InvExceptPC base c entry cont σ d s)
    (hg1 : g1.length = 16) (hdg : dg'.length = 784) (hg2 : g2.length = 48)
    (hpro : ∀ r : Reg, r ≠ .sp → t0.readReg64 r = s.readReg64 r)
    (hvpro : ∀ i, t0.readVReg128 i = s.readVReg128 i) (hsp0 : t0.sp = entry.sp - 432#64 - 2048#64)
    (hk : Keeps faWs t0 u) (hpc : u.pc = base + 0x25a8#64) :
    SepWP (stage2WordsProgram base) (returnAddress entry) u
      (faB (entry.sp - 432#64 - 2048#64) sc' N' D' T' dg' (faR0 base c entry d (fbSavedOf s) g1 g2))
      (FinalPost c entry none) := by
  have halign := fa_align entry.sp hinv.sp_aligned
  have hx18 : s.readReg64 .x18 = entry.readReg64 .x18 := by simpa using hinv.x18
  generalize hA : entry.sp - 432#64 - 2048#64 = a at halign hsp0
  unfold faR0
  rw [hA, show faB a sc' N' D' T' dg' (fbSavedCells a (fbSavedOf s) ∗ ((a + 144#64) ↦ₛ g1) ∗
      ((a + 2000#64) ↦ₛ g2) ∗ fbOuter base c entry d) =
      fbSavedCells a (fbSavedOf s) ∗ (fbSlotCells a sc' ∗ ((a + 144#64) ↦ₛ g1) ∗
        u64Buf (a + 160#64) 44 N' ∗ u64Buf (a + 512#64) 44 D' ∗ u64Buf (a + 864#64) 44 T' ∗
        ((a + 1216#64) ↦ₛ dg') ∗ ((a + 2000#64) ↦ₛ g2) ∗ fbOuter base c entry d)
      from by unfold faB; ac_rfl]
  refine fb_fail_restore base u a (fbSavedOf s) _ hpc hk.1 (hk.2.1.trans hsp0) halign ?_
  intro t' hpc' hrun' hsp' hregs' _ hv'
  rw [show fbSavedCells a (fbSavedOf s) ∗ (fbSlotCells a sc' ∗ ((a + 144#64) ↦ₛ g1) ∗
        u64Buf (a + 160#64) 44 N' ∗ u64Buf (a + 512#64) 44 D' ∗ u64Buf (a + 864#64) 44 T' ∗
        ((a + 1216#64) ↦ₛ dg') ∗ ((a + 2000#64) ↦ₛ g2) ∗ fbOuter base c entry d) =
      FbFrame a (fbSavedOf s) sc' g1 N' D' T' dg' g2 ∗
        fbOuter base c entry { d with low := fbLow (fbSavedOf s) sc' g1 N' D' T' dg' g2 }
      from by unfold FbFrame; ac_rfl]
  have e := (fb_live_split base c entry
    { d with low := fbLow (fbSavedOf s) sc' g1 N' D' T' dg' g2 }).symm
  dsimp only at e
  rw [← fbFrame_eq a _ _ _ _ _ _ _ _ hg1 hdg, ← hA, e]
  have hL := fbLow_length (fbSavedOf s) sc' g1 N' D' T' dg' g2 hg1 hdg hg2
  exact fail_exit base c entry _ t' hpc' hrun' (by rw [hsp', ← hA, fa_sp_eq]) hinv.sp_aligned
    ((hregs' .x18 (by simp)).trans ((hk.2.2.1 .x18 (by simp)).trans
      ((hpro .x18 (by simp)).trans hx18)))
    (fun i h1 h2 => (hv' i).trans ((hk.2.2.2 i).trans ((hvpro i).trans
      (by simpa using hinv.vregs i h1 h2))))
    ⟨hinv.sized.str, hL, hinv.sized.gapA, hinv.sized.gapB⟩

end SimdJson.Stage2
