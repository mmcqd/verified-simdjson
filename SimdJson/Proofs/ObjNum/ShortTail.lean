import SimdJson.Proofs.ObjNum.IntTail

/-!
# Numbers in objects: the short fraction tail (`0xf40`)

By the byte `w10` after the fraction: `,` / `}` / another terminator → `ucvtf; fdiv; fmov; orr;
stp` (the Clinger conversion, `on_clinger_store`) and the same three continuations as the
integer tail; `e`/`E` → `neg x13, x13; b 6f`; else `.Lfail`. This is `fastFracTail … false`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp fastFracTail FastScan Mant
  isTerminator isExpChar signBit clingerBits)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- What the fast parser emits for a short fraction followed by a terminator. -/
theorem on_clinger_emit (c : Call) (p sig f q : Nat)
    (hscan : fastScan (numRd c) p = fastFracTail (numRd c) false sig f q)
    (ht : isTerminator (numRd c q) = true) :
    fastNumber (inputOf c.input) (numRd c) p =
      .emit (.double (UInt64.ofNat (signBit (numRd c p == 0x2d) + clingerBits sig f))) q := by
  simp only [fastNumber, hscan, fastFracTail, ht, if_true, Bool.false_eq_true, if_false]

theorem on_neg_ofNat (n : Nat) : -(BitVec.ofNat 64 n) = BitVec.ofInt 64 (-(n : Int)) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

set_option maxHeartbeats 2000000 in
/-- **The short fraction tail.** -/
theorem on_short_tail (hSlow : StringSlowStatement) {base : BitVec 64} {c : Call} {entry : State}
    {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State}
    {sig fl q : Nat} (hS : OnSetup base c entry p σ r) (hexp : OnExp base c entry p σ r d)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hpc : s.pc = base + 0xf40#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hm : fastMant (numRd c) p = .frac false sig fl q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 fl)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q)
    (hx10 : s.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64)
    (hv1 : s.readVReg128 1#5 = (BitVec.ofNat 64 (Stage2Tables.pow10Double fl)).zeroExtend 128) :
    Run base c entry r s (LiveMemory base c entry d) := by
  obtain ⟨hs14, hf1, hf13, hq16⟩ := on_mant_fracS (numRd c) p sig fl q hm
  have hscan : fastScan (numRd c) p = fastFracTail (numRd c) false sig fl q := on_scan_mant c p hm
  have hneg : negBit (numRd c) p = if (numRd c p == 0x2d) = true then 1#64 else 0#64 := rfl
  rw [hneg] at hx11
  have hkeep : ∀ t : State, t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
        t.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) →
      InvExceptPC base c entry .objCont σ d t :=
    fun t h1 h2 h3 h4 => on_keep (Or.inr (Or.inl rfl)) hinv h1 h2 h3 h4
  have hx25 : s.readReg64 .x25 = c.tables + 256#64 := by
    have := hinv.x25; simpa [InvExceptPC] using this
  have f0 := stage2_fetch base onum_decode_0xf40
  have f1 := stage2_fetch base onum_decode_0xf44
  unfold Run
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hβ : numRd c q = β at hx10 ⊢
  -- the state after the flags and before a Clinger store
  have hk1 : ∀ t : State, t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x15] → t.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, t.readVReg128 i = s.readVReg128 i) →
      InvExceptPC base c entry .objCont σ d t ∧ t.readReg64 .x14 = BitVec.ofNat 64 sig ∧
      t.readVReg128 1#5 = (BitVec.ofNat 64 (Stage2Tables.pow10Double fl)).zeroExtend 128 ∧
      t.readReg64 .x11 = (if (numRd c p == 0x2d) = true then 1#64 else 0#64) := by
    intro t h1 h2 h3 h4
    refine ⟨hkeep t h1 h2 (fun r hr => h3 r (by intro h; apply hr; simp at h; simp [h]))
      (fun i _ => h4 i), by rw [h3 _ (by simp)]; exact hx14, by rw [h4]; exact hv1,
      by rw [h3 _ (by simp)]; exact hx11⟩
  by_cases hc : β = 0x2c
  · -- `,`
    have hc1 : ¬ ((BitVec.zeroExtend 32 β.toBitVec != 44#32) = true) := by subst hc; decide
    rw [if_neg hc1]
    have hf := on_clinger_emit c p sig fl q hscan (by rw [hβ, hc]; decide)
    refine on_clinger_store base c entry σ d _ 0xf48#64 sig fl (numRd c p == 0x2d) hS.wf ?_
      hS.room (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0xf48)
      (stage2_fetch base onum_decode_0xf4c) (stage2_fetch base onum_decode_0xf50)
      (stage2_fetch base onum_decode_0xf54) (stage2_fetch base onum_decode_0xf58) ?_ ?_ ?_
      hs14 hf1 hf13 ?_
    · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).1
    · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.1
    · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.1
    · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2
    intro t ht hinvt _
    exact on_fin_comma hS hf (by rw [hβ, hc]) (on_comma_short hSlow base c entry _ _ hS.wf) hinvt
      (by rw [ht]; rfl)
  · have hc1 : (BitVec.zeroExtend 32 β.toBitVec != 44#32) = true := by
      have : β.toBitVec ≠ 0x2c#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
      simp only [bne_iff_ne, ne_eq]; intro h; apply this; bv_decide
    rw [if_pos hc1]
    have f4 := stage2_fetch base onum_decode_0xffc
    have f5 := stage2_fetch base onum_decode_0x1000
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    by_cases hc' : β = 0x7d
    · -- `}`
      have hc2 : ¬ ((BitVec.zeroExtend 32 β.toBitVec != 125#32) = true) := by subst hc'; decide
      rw [if_neg hc2]
      have hf := on_clinger_emit c p sig fl q hscan (by rw [hβ, hc']; decide)
      refine on_clinger_store base c entry σ d _ 0x1004#64 sig fl (numRd c p == 0x2d) hS.wf ?_
        hS.room (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0x1004)
        (stage2_fetch base onum_decode_0x1008) (stage2_fetch base onum_decode_0x100c)
        (stage2_fetch base onum_decode_0x1010) (stage2_fetch base onum_decode_0x1014) ?_ ?_ ?_
        hs14 hf1 hf13 ?_
      · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).1
      · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.1
      · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.1
      · exact (hk1 _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)).2.2.2
      intro t ht hinvt _
      exact on_fin_close hS hf (by rw [hβ, hc']) hinvt (k := 0x1018#64) (by rw [ht]; rfl)
        (stage2_fetch base onum_decode_0x1018) (stage2_fetch base onum_decode_0x101c) (by bv_omega)
    · have hc2 : (BitVec.zeroExtend 32 β.toBitVec != 125#32) = true := by
        have : β.toBitVec ≠ 0x7d#8 := fun h => hc' (UInt8.toBitVec_inj.mp h)
        simp only [bne_iff_ne, ne_eq]; intro h; apply this; bv_decide
      rw [if_pos hc2]
      have hβ64 : β.toBitVec.zeroExtend 64 = BitVec.ofNat 64 β.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      refine step_ldrb_reg (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0x1020)
        (by regs_simp [hx25]) (by regs_simp [hx10, hβ64])
        (load_term base c entry d β.toNat (UInt8.toNat_lt β)) rfl ?_
      have f6 := stage2_fetch base onum_decode_0x1024
      wp_step
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hterm : isTerminator β = (Stage2Tables.terminator β.toNat == 1) := rfl
      rcases on_term01 β.toNat with ht | ht
      · rw [ht]
        have hne : (BitVec.zeroExtend 64 (BitVec.ofNat 8 0) == 0#64) = true := by decide
        rw [if_pos hne]
        have hnt : isTerminator β = false := by rw [hterm, ht]; rfl
        have f7 := stage2_fetch base onum_decode_0x1040
        have f8 := stage2_fetch base onum_decode_0x1044
        have f9 := stage2_fetch base onum_decode_0x1048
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
          have f10 := stage2_fetch base onum_decode_0x104c
          have f11 := stage2_fetch base onum_decode_0x1050
          wp_step
          try simp only [BitVec.add_assoc, BitVec.reduceAdd]
          wp_step
          try simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hsc : fastScan (numRd c) p = fastExp (numRd c) sig (-(fl : Int)) q := by
            rw [hscan]; simp only [fastFracTail, hβ, hnt, he]; rfl
          refine hexp _ sig (-(fl : Int)) q (by simp) (by simp [hrun]) ?_ (by regs_simp [hx9])
            (by rw [hneg]; regs_simp [hx11]) (by regs_simp [hx12]) (by omega) (by regs_simp [hx14])
            (by regs_simp [hx13]; exact on_neg_ofNat fl) (by omega) (by omega) hsc
          refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i _ => by simp)
          have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
          have h13 : r ≠ .x13 := by intro h; subst h; simp at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15,
            Arm64.State.readReg64_writeReg64_ne _ _ _ _ h13]
        · have hc3 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.ofNat 64 β.toNat)) ||| 137438953504#64) != 101#32) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact he ((on_exp_char' β).mpr h)
          rw [if_pos hc3]
          have hsc : fastScan (numRd c) p = .fail := by
            rw [hscan]; simp only [fastFracTail, hβ, hnt, Bool.false_eq_true, if_false]
            simp only [Bool.not_eq_true] at he; rw [he]; rfl
          rw [on_fail_r hS hsc]
          refine on_fail (cont := .objCont) (σ := σ) ?_ (by simp) (by simp [hrun])
          refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i _ => by simp)
          have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15]
      · rw [ht]
        have hne : ¬ ((BitVec.zeroExtend 64 (BitVec.ofNat 8 1) == 0#64) = true) := by decide
        rw [if_neg hne]
        have hf := on_clinger_emit c p sig fl q hscan (by rw [hβ, hterm, ht]; rfl)
        refine on_clinger_store base c entry σ d _ 0x1028#64 sig fl (numRd c p == 0x2d) hS.wf ?_
          hS.room (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0x1028)
          (stage2_fetch base onum_decode_0x102c) (stage2_fetch base onum_decode_0x1030)
          (stage2_fetch base onum_decode_0x1034) (stage2_fetch base onum_decode_0x1038) ?_ ?_ ?_
          hs14 hf1 hf13 ?_
        · exact (hk1 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).1
        · exact (hk1 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.1
        · exact (hk1 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.1
        · exact (hk1 _ (by simp [hrun]) (by simp) (fun r hr => by simp at hr; simp [hr]) (fun i => by simp)).2.2.2
        intro t ht' hinvt _
        exact on_fin_cont hS hf hinvt (k := 0x103c#64) (by rw [ht']; rfl)
          (stage2_fetch base onum_decode_0x103c) (by bv_omega)

end SimdJson.Stage2
