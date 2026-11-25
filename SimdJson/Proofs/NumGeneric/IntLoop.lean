import SimdJson.Proofs.NumGeneric.Steps

/-!
# `.Lnum_generic`: the integer-digit loop (`1:`, `0x1ee0`–`0x1f18`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

open SimdJson.Model.Stage2 (Input inputOf byte digitVal genInt)

theorem ng_isDigit_toNat (u : UInt8) : isDigit u = decide (48 ≤ u.toNat ∧ u.toNat ≤ 57) := by
  unfold isDigit
  simp only [UInt8.le_iff_toNat_le, Bool.decide_and]
  rfl

theorem ng_digit_cond (u : UInt8) :
    (9#32).ult (u.toBitVec.zeroExtend 32 - 48#32) = !isDigit u := by
  rw [ng_isDigit_toNat]
  have hu := u.toNat_lt
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  by_cases h : 48 ≤ u.toNat ∧ u.toNat ≤ 57
  · simp only [h, decide_true, Bool.not_true]; simp; omega
  · simp only [h, decide_false, Bool.not_false]; simp; omega

theorem ng_digit_val (u : UInt8) (h : isDigit u = true) :
    BitVec.zeroExtend 64 (u.toBitVec.zeroExtend 32 - 48#32) = BitVec.ofNat 64 (digitVal u) := by
  rw [ng_isDigit_toNat] at h
  simp at h
  apply BitVec.eq_of_toNat_eq
  have hu := u.toNat_lt
  simp [digitVal, BitVec.toNat_sub]
  omega

theorem ng_umulh10_toNat (x : BitVec 64) :
    (BitVec.truncate 64 ((BitVec.zeroExtend 128 x * 10#128) >>> 64)).toNat = x.toNat * 10 / 2 ^ 64 := by
  have hx := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.shiftRight_eq_div_pow]
  have h0 : x.toNat % 2 ^ 128 = x.toNat := Nat.mod_eq_of_lt (by omega)
  have h1 : x.toNat * (10 % 2 ^ 128) % 2 ^ 128 = x.toNat * 10 := by
    rw [Nat.mod_eq_of_lt (by omega : 10 < 2 ^ 128)]; exact Nat.mod_eq_of_lt (by omega)
  rw [h0, h1]
  exact Nat.mod_eq_of_lt (by omega)

theorem ng_ovf_eq (x d : BitVec 64) (hd : d.toNat < 10) :
    ((if (x * 10#64).ule (x * 10#64 + d) = true then
        BitVec.truncate 64 ((BitVec.zeroExtend 128 x * 10#128) >>> 64)
      else BitVec.truncate 64 ((BitVec.zeroExtend 128 x * 10#128) >>> 64) + 1#64) == 0#64)
      = decide (x.toNat * 10 + d.toNat < 2 ^ 64) := by
  have hH := ng_umulh10_toNat x
  have hx := x.isLt
  have hm : (x * 10#64).toNat = x.toNat * 10 % 2 ^ 64 := by simp [BitVec.toNat_mul]
  have ha : (x * 10#64 + d).toNat = (x.toNat * 10 % 2 ^ 64 + d.toNat) % 2 ^ 64 := by
    simp [BitVec.toNat_add, hm]
  generalize BitVec.truncate 64 ((BitVec.zeroExtend 128 x * 10#128) >>> 64) = H at hH ⊢
  by_cases hc : (x * 10#64).ule (x * 10#64 + d) = true
  · rw [if_pos hc]
    simp only [BitVec.ule, decide_eq_true_eq, hm, ha] at hc
    have : x.toNat * 10 % 2 ^ 64 + d.toNat < 2 ^ 64 := by
      rcases Nat.lt_or_ge (x.toNat * 10 % 2 ^ 64 + d.toNat) (2 ^ 64) with h | h
      · exact h
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at hc; omega
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hH]
    simp; omega
  · rw [if_neg hc]
    simp only [BitVec.ule, decide_eq_true_eq, hm, ha, Bool.not_eq_true, decide_eq_false_iff_not] at hc
    have : 2 ^ 64 ≤ x.toNat * 10 % 2 ^ 64 + d.toNat := by
      rcases Nat.lt_or_ge (x.toNat * 10 % 2 ^ 64 + d.toNat) (2 ^ 64) with h | h
      · rw [Nat.mod_eq_of_lt h] at hc; omega
      · exact h
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    simp [BitVec.toNat_add, hH]
    constructor
    · intro h; omega
    · intro h; omega

theorem ng_addr_succ (buf : BitVec 64) (i : Nat) :
    buf + BitVec.ofNat 64 i + 1#64 = buf + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem ng_addr_ult (buf : BitVec 64) (i n : Nat) (hnw : buf.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (buf + BitVec.ofNat 64 i).ult (buf + BitVec.ofNat 64 n) = decide (i < n) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

theorem ng_addr_ule (buf : BitVec 64) (i n : Nat) (hnw : buf.toNat + n < 2 ^ 64) (hi : i ≤ n) :
    (buf + BitVec.ofNat 64 n).ule (buf + BitVec.ofNat 64 i) = decide (n ≤ i) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

/-- Discharge `NgK ws s t` for a symbolic `t` built from `s` by register writes. -/
macro "ng_gk_tac" : tactic => `(tactic| (
  refine ⟨by simp [*], by simp, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    regs_simp []
    all_goals simp [hr]
  · intro i hi
    obtain ⟨v0, v1, v2, v3, v4⟩ := ng_vreg_ne_of_ge5 hi
    simp [v0, v1, v2, v3, v4]))

/-- One pass of `1:` at a byte inside the input. -/
theorem ng_int_iter {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (n i sig : Nat) (u : UInt8)
    (r o : Bool)
    (hpc : s.pc = base + 0x1ee0#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 i)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 n)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig)
    (h14 : s.readReg64 .x14 = 10#64) (h15 : s.readReg64 .x15 = ngFl false r o)
    (hi : i < n) (hnw : buf.toNat + n < 2 ^ 64) (hsig : sig < 2 ^ 64)
    (hload : SepLoad8 (buf + BitVec.ofNat 64 i) P u.toBitVec)
    (kstop : ∀ t, t.pc = base + 0x1f2c#64 → NgK [.x10, .x12] s t → isDigit u = false →
      t.readReg64 .x10 = u.toBitVec.zeroExtend 64 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (knext : ∀ t, t.pc = base + 0x1ee0#64 → NgK [.x10, .x12, .x13, .x15, .x19, .x21] s t →
      isDigit u = true →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (i + 1) →
      t.readReg64 .x21 = BitVec.ofNat 64 ((sig * 10 + digitVal u) % 2 ^ 64) →
      t.readReg64 .x15 = ngFl false r (o || decide (2 ^ 64 ≤ sig * 10 + digitVal u)) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1ee0
  have hf1 := stage2_fetch base numr_decode_0x1ee4
  have hf2 := stage2_fetch base numr_decode_0x1ee8
  have hf3 := stage2_fetch base numr_decode_0x1eec
  have hf4 := stage2_fetch base numr_decode_0x1ef0
  have hf5 := stage2_fetch base numr_decode_0x1ef4
  have hf6 := stage2_fetch base numr_decode_0x1ef8
  have hf7 := stage2_fetch base numr_decode_0x1efc
  have hf8 := stage2_fetch base numr_decode_0x1f00
  have hf9 := stage2_fetch base numr_decode_0x1f04
  have hf10 := stage2_fetch base numr_decode_0x1f08
  have hf11 := stage2_fetch base numr_decode_0x1f0c
  have hf12 := stage2_fetch base numr_decode_0x1f10
  have hf13 := stage2_fetch base numr_decode_0x1f14
  have hf14 := stage2_fetch base numr_decode_0x1f18
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  rw [ng_addr_ule buf i n hnw (by omega)]
  simp only [show decide (n ≤ i) = false by simp; omega, Bool.false_eq_true, ite_false]
  refine ng_gen_step_ldrb (by simp) (by simp [hrun]) hf2 (by regs_simp [h19]) hload rfl ?_
  wp_step; wp_step; wp_step
  rw [ng_digit_cond u]
  cases hd : isDigit u
  · simp only [Bool.not_false, ite_true]
    exact kstop _ (by simp) (by ng_gk_tac) hd (by regs_simp [])
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ng_digit_val u hd]
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    have hdv : digitVal u < 10 := by
      rw [ng_isDigit_toNat] at hd; simp at hd; simp only [digitVal]; omega
    have hdv' : (BitVec.ofNat 64 (digitVal u)).toNat < 10 := by simp; omega
    have hs' : (BitVec.ofNat 64 sig).toNat = sig := by simp; omega
    have hdn : (BitVec.ofNat 64 (digitVal u)).toNat = digitVal u := by simp; omega
    rw [ng_ovf_eq _ _ hdv', ngFl_ovf, hs', hdn]
    refine knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) ?_ ?_
    · regs_simp []
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_mul]
    · regs_simp []
      rw [show (!decide (sig * 10 + digitVal u < 2 ^ 64)) = decide (2 ^ 64 ≤ sig * 10 + digitVal u)
        from (by rw [Bool.eq_iff_iff]; simp)]

/-- `1:` at the end of the input: `b.hs .Lng_end_int`. -/
theorem ng_int_end {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (x : BitVec 64)
    (hpc : s.pc = base + 0x1ee0#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = x) (h1 : s.readReg64 .x1 = x)
    (k : ∀ t, t.pc = base + 0x1f1c#64 → NgK [] s t → SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1ee0
  have hf1 := stage2_fetch base numr_decode_0x1ee4
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  exact k _ (by simp) (by ng_gk_tac)

theorem ng_genInt_sig_lt (inp : Input) (fuel i sig : Nat) (o : Bool) (h : sig < 2 ^ 64) :
    (genInt inp fuel i sig o).2.1 < 2 ^ 64 := by
  induction fuel generalizing i sig o with
  | zero => simpa [genInt] using h
  | succ fuel ih =>
    unfold genInt
    split
    · exact ih _ _ _ (Nat.mod_lt _ (by decide))
    · exact h

theorem ng_genInt_pos (inp : Input) (fuel i sig : Nat) (o : Bool) :
    i ≤ (genInt inp fuel i sig o).1 ∧ (genInt inp fuel i sig o).1 ≤ i + fuel := by
  induction fuel generalizing i sig o with
  | zero => simp [genInt]
  | succ fuel ih =>
    unfold genInt
    dsimp only
    split
    · have := ih (i + 1) ((sig * 10 + digitVal (byte inp i)) % 2 ^ 64)
        (o || decide (2 ^ 64 ≤ sig * 10 + digitVal (byte inp i)))
      omega
    · simp

/-- **The integer-digit loop** `1:` from position `i`, computing `genInt`. -/
theorem ng_int_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (inp : Input) (base : BitVec 64) (P : SepProp) (buf : BitVec 64) (r : Bool)
    (hnw : buf.toNat + inp.bytes.size < 2 ^ 64)
    (hload : ∀ j, j < inp.bytes.size → SepLoad8 (buf + BitVec.ofNat 64 j) P (byte inp j).toBitVec) :
    ∀ (fuel i sig : Nat) (o : Bool) (s : State), i + fuel = inp.bytes.size → sig < 2 ^ 64 →
    s.pc = base + 0x1ee0#64 → s.status = .Running →
    s.readReg64 .x19 = buf + BitVec.ofNat 64 i →
    s.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size →
    s.readReg64 .x21 = BitVec.ofNat 64 sig →
    s.readReg64 .x14 = 10#64 → s.readReg64 .x15 = ngFl false r o →
    (∀ t, NgK [.x10, .x12, .x13, .x15, .x19, .x21] s t →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (genInt inp fuel i sig o).1 →
      t.readReg64 .x21 = BitVec.ofNat 64 (genInt inp fuel i sig o).2.1 →
      t.readReg64 .x15 = ngFl false r (genInt inp fuel i sig o).2.2 →
      ((genInt inp fuel i sig o).1 = inp.bytes.size ∧ t.pc = base + 0x1f1c#64) ∨
      ((genInt inp fuel i sig o).1 < inp.bytes.size ∧
        isDigit (byte inp (genInt inp fuel i sig o).1) = false ∧
        t.readReg64 .x10 = (byte inp (genInt inp fuel i sig o).1).toBitVec.zeroExtend 64 ∧
        t.pc = base + 0x1f2c#64) →
      SepWP (stage2WordsProgram base) tpc t P post) →
    SepWP (stage2WordsProgram base) tpc s P post := by
  intro fuel
  induction fuel with
  | zero =>
    intro i sig o s hi hsig hpc hrun h19 h1 h21 h14 h15 k
    have hi' : i = inp.bytes.size := by omega
    subst hi'
    refine ng_int_end base s P _ hpc hrun h19 h1 ?_
    intro t hpct hk
    have hg : genInt inp 0 inp.bytes.size sig o = (inp.bytes.size, sig, o) := rfl
    rw [hg] at k
    exact k t (hk.mono (by simp)) ((hk.regs .x19 (by simp)).trans h19)
      ((hk.regs .x21 (by simp)).trans h21) ((hk.regs .x15 (by simp)).trans h15) (Or.inl ⟨rfl, hpct⟩)
  | succ fuel ih =>
    intro i sig o s hi hsig hpc hrun h19 h1 h21 h14 h15 k
    have hlt : i < inp.bytes.size := by omega
    refine ng_int_iter base s P buf inp.bytes.size i sig (byte inp i) r o hpc hrun h19 h1 h21 h14 h15
      hlt hnw hsig (hload i hlt) ?_ ?_
    · intro t hpct hk hd hx10
      have hg : genInt inp (fuel + 1) i sig o = (i, sig, o) := by
        simp [genInt, hd]
      rw [hg] at k
      exact k t (hk.mono (by simp)) ((hk.regs .x19 (by simp)).trans h19)
        ((hk.regs .x21 (by simp)).trans h21) ((hk.regs .x15 (by simp)).trans h15)
        (Or.inr ⟨hlt, hd, hx10, hpct⟩)
    · intro t hpct hk hd h19' h21' h15'
      have hg : genInt inp (fuel + 1) i sig o = genInt inp fuel (i + 1)
          ((sig * 10 + digitVal (byte inp i)) % 2 ^ 64)
          (o || decide (2 ^ 64 ≤ sig * 10 + digitVal (byte inp i))) := by
        conv => lhs; unfold genInt
        simp [hlt, hd]
      rw [hg] at k
      refine ih (i + 1) _ _ t (by omega) (Nat.mod_lt _ (by decide)) hpct hk.run h19'
        ((hk.regs .x1 (by simp)).trans h1) h21' ((hk.regs .x14 (by simp)).trans h14) h15' ?_
      intro t' hk' a b c d
      exact k t' (hk.trans hk') a b c d

end SimdJson.Stage2
