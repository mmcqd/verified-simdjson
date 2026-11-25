import SimdJson.Proofs.ObjNum.ElSites

/-!
# Numbers in objects: the exponent parser and the branch after it

`on_exp`: from `6:` (`0x12dc`), the inline exponent parser (`fast_exp_obj`) fails, defers to
`9:` (`OnGen`), or reaches `0x1384` with the exponent `e` and the byte after it in `w10`; there
`cmp w10, #','; b.eq 21b; cmp w10, #'}'; b.eq 22f; ldrb w15, [x25, x10]; cbz w15, .Lfail;
b 23f` goes on to the inline conversion for that byte.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastExp FastScan isTerminator)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 2000000 in
/-- **The exponent parser and the branch after it.** -/
theorem on_exp {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} (hS : OnSetup base c entry p σ r)
    (h21 : OnEl base c entry p σ r d 0x1110#64 (· = 0x2c))
    (h22 : OnEl base c entry p σ r d 0x13b8#64 (· = 0x7d))
    (h23 : OnEl base c entry p σ r d 0x1450#64 (fun b => isTerminator b = true))
    (hgen : OnGen base c entry p σ r d) :
    OnExp base c entry p σ r d := by
  intro s sig ebase x hpc hrun hinv hx9 hx11 hx12 hxp hx14 hx13 heb1 heb2 hscan
  have hp := hS.hp
  have hkeep : ∀ {ws : List Reg} {vs : List (BitVec 5)} {t : State}, KeepsVT ws vs s t →
      (∀ r, r ∈ ws → r ∈ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30]) →
      (∀ i : BitVec 5, i ∈ vs → i.toNat < 8) →
      InvExceptPC base c entry .objCont σ d t := by
    intro ws vs t hk hws hvs
    obtain ⟨h1, h2, h3, h4⟩ := hk
    exact on_keep (Or.inr (Or.inl rfl)) hinv h1 h2
      (fun r hr => h3 r (fun h => hr (hws r h)))
      (fun i hi => h4 i (fun h => by have := hvs i h; omega))
  unfold Run
  refine fast_exp_obj base c entry d s (numRd c) sig ebase x hS.wf hpc hrun
    (fun i _ => (NumMant.padByte_eq c i).symm) hx12 (by omega) hx14 hx13 ?_ ?_ ?_
  · -- `.Lfail`
    intro hfe s' hpc' hk
    have hr := on_fail_r hS (hscan.trans hfe)
    subst hr
    exact on_fail (hkeep hk (by simp) (by simp)) hpc' hk.1
  · -- `9:`
    intro _ s' hpc' hk
    exact hgen s' hpc' hk.1 (hkeep hk (by simp) (by simp)) (by rw [hk.2.2.1 _ (by simp)]; exact hx9)
      (by rw [hk.2.2.1 _ (by simp)]; exact hx11)
  · intro e q hfe hq1 hq2 he1 he2 s' hpc' hk h14 h13 h10
    have hinv' := hkeep hk (by simp) (by simp)
    have hrun' := hk.1
    have h9 : s'.readReg64 .x9 = BitVec.ofNat 64 p := by rw [hk.2.2.1 _ (by simp)]; exact hx9
    have h11 : s'.readReg64 .x11 = negBit (numRd c) p := by
      rw [hk.2.2.1 _ (by simp)]; exact hx11
    have hx25 : s'.readReg64 .x25 = c.tables + 256#64 := by
      have := hinv'.x25; simpa [InvExceptPC] using this
    have he1' : -2 ^ 63 ≤ e := by omega
    have he2' : e < 2 ^ 63 := by omega
    have f0 := stage2_fetch base onum_decode_0x1384
    have f1 := stage2_fetch base onum_decode_0x1388
    have f2 := stage2_fetch base onum_decode_0x138c
    have f3 := stage2_fetch base onum_decode_0x1390
    generalize hβ : numRd c q = β at h10 hfe
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hk2 : ∀ t : State, t.status = .Running → t.sp = s'.sp →
        (∀ r : Reg, r ∉ [Reg.x15] → t.readReg64 r = s'.readReg64 r) →
        (∀ i : BitVec 5, t.readVReg128 i = s'.readVReg128 i) →
        InvExceptPC base c entry .objCont σ d t ∧ t.readReg64 .x9 = BitVec.ofNat 64 p ∧
        t.readReg64 .x11 = negBit (numRd c) p ∧ t.readReg64 .x14 = BitVec.ofNat 64 sig ∧
        t.readReg64 .x13 = BitVec.ofInt 64 e := by
      intro t a1 a2 a3 a4
      refine ⟨on_keep (Or.inr (Or.inl rfl)) hinv' a1 a2
        (fun r hr => a3 r (by intro h; apply hr; simp at h; simp [h])) (fun i _ => a4 i),
        by rw [a3 _ (by simp)]; exact h9, by rw [a3 _ (by simp)]; exact h11,
        by rw [a3 _ (by simp)]; exact h14, by rw [a3 _ (by simp)]; exact h13⟩
    by_cases hc : β = 0x2c
    · have hc1 : (BitVec.zeroExtend 32 β.toBitVec == 44#32) = true := by subst hc; decide
      rw [if_pos hc1]
      have hsc : fastScan (numRd c) p = .el sig e q := by
        rw [hscan, hfe, hc]; rfl
      obtain ⟨a1, a2, a3, a4, a5⟩ := hk2 ((s'.setPState (subsPState32 (BitVec.zeroExtend 32
        β.toBitVec) 44#32)).setPC (base + 4368#64)) (by simp [hrun']) (by simp)
        (fun r _ => by simp) (fun i => by simp)
      exact h21 _ sig e q (by simp) (by simp [hrun']) a1 a2 a3 a4 a5 he1' he2' hsc (by rw [hβ, hc])
    · have hc1 : ¬ ((BitVec.zeroExtend 32 β.toBitVec == 44#32) = true) := by
        have : β.toBitVec ≠ 0x2c#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
        simp only [beq_iff_eq]; intro h; apply this; bv_decide
      rw [if_neg hc1]
      wp_step
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      wp_step
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      by_cases hc' : β = 0x7d
      · have hc2 : (BitVec.zeroExtend 32 β.toBitVec == 125#32) = true := by subst hc'; decide
        rw [if_pos hc2]
        have hsc : fastScan (numRd c) p = .el sig e q := by
          rw [hscan, hfe, hc']; rfl
        refine h22 _ sig e q (by simp) (by simp [hrun']) ?_ ?_ ?_ ?_ ?_ he1' he2' hsc (by show numRd c q = 0x7d; rw [hβ, hc'])
        all_goals first
          | exact (hk2 _ (by simp [hrun']) (by simp) (fun r _ => by simp) (fun i => by simp)).1
          | exact (hk2 _ (by simp [hrun']) (by simp) (fun r _ => by simp) (fun i => by simp)).2.1
          | exact (hk2 _ (by simp [hrun']) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.1
          | exact (hk2 _ (by simp [hrun']) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.1
          | exact (hk2 _ (by simp [hrun']) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.2
      · have hc2 : ¬ ((BitVec.zeroExtend 32 β.toBitVec == 125#32) = true) := by
          have : β.toBitVec ≠ 0x7d#8 := fun h => hc' (UInt8.toBitVec_inj.mp h)
          simp only [beq_iff_eq]; intro h; apply this; bv_decide
        rw [if_neg hc2]
        have hβ64 : β.toBitVec.zeroExtend 64 = BitVec.ofNat 64 β.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        refine step_ldrb_reg (by simp) (by simp [hrun']) (stage2_fetch base onum_decode_0x1394)
          (by regs_simp [hx25]) (by regs_simp [h10, hβ64])
          (load_term base c entry d β.toNat (UInt8.toNat_lt β)) rfl ?_
        have f6 := stage2_fetch base onum_decode_0x1398
        have f7 := stage2_fetch base onum_decode_0x139c
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hterm : isTerminator β = (Stage2Tables.terminator β.toNat == 1) := rfl
        rcases on_term01 β.toNat with ht | ht
        · rw [ht]
          have hne : (BitVec.zeroExtend 64 (BitVec.ofNat 8 0) == 0#64) = true := by decide
          rw [if_pos hne]
          have hsc : fastScan (numRd c) p = .fail := by
            rw [hscan, hfe, hterm, ht]; rfl
          rw [on_fail_r hS hsc]
          refine on_fail (cont := .objCont) (σ := σ) ?_ (by simp) (by simp [hrun'])
          exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr])
            (fun i => by simp)).1
        · rw [ht]
          have hne : ¬ ((BitVec.zeroExtend 64 (BitVec.ofNat 8 1) == 0#64) = true) := by decide
          rw [if_neg hne]
          wp_step
          try simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hsc : fastScan (numRd c) p = .el sig e q := by
            rw [hscan, hfe, hterm, ht]; rfl
          refine h23 _ sig e q (by simp) (by simp [hrun']) ?_ ?_ ?_ ?_ ?_ he1' he2' hsc
            (by show isTerminator (numRd c q) = true; rw [hβ, hterm, ht]; rfl)
          all_goals first
            | exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).1
            | exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.1
            | exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.1
            | exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.1
            | exact (hk2 _ (by simp [hrun']) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.2

end SimdJson.Stage2
