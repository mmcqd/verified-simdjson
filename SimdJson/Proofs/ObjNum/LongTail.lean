import SimdJson.Proofs.ObjNum.ExpTail

/-!
# Numbers in objects: the long fraction tail (`0x1108`, label `20:`)

`cmp w10, #','; b.ne 20f` → `21:`; `20: cmp w10, #'}'; b.eq 22f; ldrb w15, [x25, x10];
cbnz w15, 23f; orr w15, w10, #0x20; cmp w15, #'e'; b.ne .Lfail` → `6:`. This is
`fastFracTail … true`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp fastFracTail FastScan Mant
  isTerminator isExpChar)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 2000000 in
/-- **The long fraction tail.** -/
theorem on_long_tail {base : BitVec 64} {c : Call} {entry : State}
    {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State}
    {sig f q : Nat} (hS : OnSetup base c entry p σ r)
    (h21 : OnEl base c entry p σ r d 0x1110#64 (· = 0x2c))
    (h22 : OnEl base c entry p σ r d 0x13b8#64 (· = 0x7d))
    (h23 : OnEl base c entry p σ r d 0x1450#64 (fun b => isTerminator b = true))
    (hexp : OnExp base c entry p σ r d)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hpc : s.pc = base + 0x1108#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hm : fastMant (numRd c) p = .frac true sig f q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)))
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q)
    (hx10 : s.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64) :
    Run base c entry r s (LiveMemory base c entry d) := by
  obtain ⟨hs19, hf1, hf20, hq22⟩ := on_mant_fracL (numRd c) p sig f q hm
  have hscan : fastScan (numRd c) p = fastFracTail (numRd c) true sig f q := on_scan_mant c p hm
  have hx25 : s.readReg64 .x25 = c.tables + 256#64 := by
    have := hinv.x25; simpa [InvExceptPC] using this
  have hk2 : ∀ t : State, t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x15] → t.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, t.readVReg128 i = s.readVReg128 i) →
      InvExceptPC base c entry .objCont σ d t ∧ t.readReg64 .x9 = BitVec.ofNat 64 p ∧
      t.readReg64 .x11 = negBit (numRd c) p ∧ t.readReg64 .x14 = BitVec.ofNat 64 sig ∧
      t.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)) := by
    intro t a1 a2 a3 a4
    refine ⟨on_keep (Or.inr (Or.inl rfl)) hinv a1 a2
      (fun r hr => a3 r (by intro h; apply hr; simp at h; simp [h])) (fun i _ => a4 i),
      by rw [a3 _ (by simp)]; exact hx9, by rw [a3 _ (by simp)]; exact hx11,
      by rw [a3 _ (by simp)]; exact hx14, by rw [a3 _ (by simp)]; exact hx13⟩
  have he1 : -2 ^ 63 ≤ -(f : Int) := by omega
  have he2 : -(f : Int) < 2 ^ 63 := by omega
  have f0 := stage2_fetch base onum_decode_0x1108
  have f1 := stage2_fetch base onum_decode_0x110c
  unfold Run
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hβ : numRd c q = β at hx10 ⊢
  by_cases hc : β = 0x2c
  · have hc1 : ¬ ((BitVec.zeroExtend 32 β.toBitVec != 44#32) = true) := by subst hc; decide
    rw [if_neg hc1]
    have hsc : fastScan (numRd c) p = .el sig (-(f : Int)) q := by
      rw [hscan]; simp only [fastFracTail, hβ, hc]; rfl
    refine h21 _ sig _ q (by simp) (by simp [hrun]) ?_ ?_ ?_ ?_ ?_ he1 he2 hsc
      (by show numRd c q = 0x2c; rw [hβ, hc])
    all_goals first
      | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).1
      | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.1
      | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.1
      | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.1
      | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.2
  · have hc1 : (BitVec.zeroExtend 32 β.toBitVec != 44#32) = true := by
      have : β.toBitVec ≠ 0x2c#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
      simp only [bne_iff_ne, ne_eq]; intro h; apply this; bv_decide
    rw [if_pos hc1]
    have f2 := stage2_fetch base onum_decode_0x12c0
    have f3 := stage2_fetch base onum_decode_0x12c4
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    by_cases hc' : β = 0x7d
    · have hc2 : (BitVec.zeroExtend 32 β.toBitVec == 125#32) = true := by subst hc'; decide
      rw [if_pos hc2]
      have hsc : fastScan (numRd c) p = .el sig (-(f : Int)) q := by
        rw [hscan]; simp only [fastFracTail, hβ, hc']; rfl
      refine h22 _ sig _ q (by simp) (by simp [hrun]) ?_ ?_ ?_ ?_ ?_ he1 he2 hsc
        (by show numRd c q = 0x7d; rw [hβ, hc'])
      all_goals first
        | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).1
        | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.1
        | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.1
        | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.1
        | exact (hk2 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2.2
    · have hc2 : ¬ ((BitVec.zeroExtend 32 β.toBitVec == 125#32) = true) := by
        have : β.toBitVec ≠ 0x7d#8 := fun h => hc' (UInt8.toBitVec_inj.mp h)
        simp only [beq_iff_eq]; intro h; apply this; bv_decide
      rw [if_neg hc2]
      have hβ64 : β.toBitVec.zeroExtend 64 = BitVec.ofNat 64 β.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      refine step_ldrb_reg (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0x12c8)
        (by regs_simp [hx25]) (by regs_simp [hx10, hβ64])
        (load_term base c entry d β.toNat (UInt8.toNat_lt β)) rfl ?_
      have f6 := stage2_fetch base onum_decode_0x12cc
      wp_step
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hterm : isTerminator β = (Stage2Tables.terminator β.toNat == 1) := rfl
      rcases on_term01 β.toNat with ht | ht
      · rw [ht]
        have hne : ¬ (¬(BitVec.zeroExtend 64 (BitVec.ofNat 8 0) == 0#64) = true) := by decide
        rw [if_neg hne]
        have hnt : isTerminator β = false := by rw [hterm, ht]; rfl
        have f7 := stage2_fetch base onum_decode_0x12d0
        have f8 := stage2_fetch base onum_decode_0x12d4
        have f9 := stage2_fetch base onum_decode_0x12d8
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        by_cases he : isExpChar β = true
        · have hc3 : ¬ ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.ofNat 64 β.toNat)) ||| 137438953504#64) != 101#32) = true) := by
            rw [(on_exp_char' β).mp he]; decide
          rw [if_neg hc3]
          have hsc : fastScan (numRd c) p = fastExp (numRd c) sig (-(f : Int)) q := by
            rw [hscan]; simp only [fastFracTail, hβ, hnt, he]; rfl
          refine hexp _ sig (-(f : Int)) q (by simp) (by simp [hrun]) ?_ ?_ ?_ ?_ (by omega) ?_ ?_
            (by omega) (by omega) hsc
          all_goals first
            | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).1
            | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.1
            | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.1
            | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.1
            | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.2
            | regs_simp [hx12]
        · have hc3 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.ofNat 64 β.toNat)) ||| 137438953504#64) != 101#32) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact he ((on_exp_char' β).mpr h)
          rw [if_pos hc3]
          have hsc : fastScan (numRd c) p = .fail := by
            rw [hscan]; simp only [fastFracTail, hβ, hnt, Bool.false_eq_true, if_false]
            simp only [Bool.not_eq_true] at he; rw [he]; rfl
          rw [on_fail_r hS hsc]
          refine on_fail (cont := .objCont) (σ := σ) ?_ (by simp) (by simp [hrun])
          exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr])
            (fun i => by simp)).1
      · rw [ht]
        have hne : ¬(BitVec.zeroExtend 64 (BitVec.ofNat 8 1) == 0#64) = true := by decide
        rw [if_pos hne]
        have hsc : fastScan (numRd c) p = .el sig (-(f : Int)) q := by
          rw [hscan]; simp only [fastFracTail, hβ, hterm, ht]; rfl
        refine h23 _ sig _ q (by simp) (by simp [hrun]) ?_ ?_ ?_ ?_ ?_ he1 he2 hsc
          (by show isTerminator (numRd c q) = true; rw [hβ, hterm, ht]; rfl)
        all_goals first
          | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).1
          | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.1
          | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.1
          | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.1
          | exact (hk2 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2.2

end SimdJson.Stage2
