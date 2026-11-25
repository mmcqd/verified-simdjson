import SimdJson.Proofs.NumGeneric.Checks

/-!
# `.Lnum_generic`: the endings that write the tape, and `.Lng_float`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (numberWords signBit)

set_option linter.literalFetch false

theorem ng_sle0 (sig : Nat) (h : sig < 2 ^ 64) :
    (0#64).sle (BitVec.ofNat 64 sig) = decide (sig < 2 ^ 63) := by
  have e : (0#64).sle (BitVec.ofNat 64 sig) = !(BitVec.ofNat 64 sig).msb := by
    generalize BitVec.ofNat 64 sig = x; bv_decide
  rw [e, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [Bool.eq_iff_iff]; simp

theorem ng_words_pos (sig : Nat) (h : sig < 2 ^ 64) :
    (numberWords (if sig < 2 ^ 63 then .int sig else .uint sig)).1.toBitVec =
      (if sig < 2 ^ 63 then 7782220156096217088#64 else 8430738502437568512#64) ∧
    (numberWords (if sig < 2 ^ 63 then .int sig else .uint sig)).2.toBitVec =
      BitVec.ofNat 64 sig := by
  by_cases hs : sig < 2 ^ 63
  · simp only [hs, ite_true, numberWords]
    refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.ofInt, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat]
    have : ((sig : Int) % 2 ^ 64).toNat = sig := by omega
    rw [this]; simp
  · simp only [hs, ite_false, numberWords]
    refine ⟨rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp

/-- `0x20bc`: the non-negative integer, tag `l` below `2^63`, else `u`. -/
theorem ng_pos_store {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 : BitVec 64) (R : SepProp) (sig : Nat)
    (hpc : s.pc = base + 0x20bc#64) (hrun : s.status = .Running)
    (h4 : s.readReg64 .x4 = a) (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (k : ∀ t, t.pc = base + 0x214c#64 → NgK [.x4, .x12, .x13] s t → t.readReg64 .x4 = a + 16#64 →
      SepWP (stage2WordsProgram base) tpc t
        ((a ↦₆₄ (numberWords (if sig < 2 ^ 63 then .int sig else .uint sig)).1.toBitVec) ∗
          ((a + 8#64) ↦₆₄ (numberWords (if sig < 2 ^ 63 then .int sig else .uint sig)).2.toBitVec) ∗ R)
        post) :
    SepWP (stage2WordsProgram base) tpc s ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post := by
  have hf0 := stage2_fetch base numr_decode_0x20bc
  have hf1 := stage2_fetch base numr_decode_0x20c0
  have hf2 := stage2_fetch base numr_decode_0x20c4
  have hf3 := stage2_fetch base numr_decode_0x20c8
  have hf4 := stage2_fetch base numr_decode_0x20cc
  have hf5 := stage2_fetch base numr_decode_0x20d0
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step
  obtain ⟨e1, e2⟩ := ng_words_pos sig hsig
  rw [e1, e2] at k
  rw [ng_sle0 sig hsig]
  simp only [decide_eq_true_eq]
  exact k _ (by simp) (by ng_gk_tac) (by regs_simp [])

theorem ng_words_neg (sig : Nat) (h : sig < 2 ^ 64) :
    (numberWords (.int (-(sig : Int)))).1.toBitVec = 7782220156096217088#64 ∧
    (numberWords (.int (-(sig : Int)))).2.toBitVec = -BitVec.ofNat 64 sig := by
  refine ⟨rfl, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [numberWords, UInt64.ofInt, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', UInt64.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_neg]
  omega

/-- `8:` (`0x20d4`): a negative integer, at most `2^63` in magnitude. -/
theorem ng_neg_store {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 : BitVec 64) (R : SepProp) (sig : Nat)
    (hpc : s.pc = base + 0x20d4#64) (hrun : s.status = .Running)
    (h4 : s.readReg64 .x4 = a) (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x12] s t → 2 ^ 63 < sig →
      SepWP (stage2WordsProgram base) tpc t ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post)
    (k : ∀ t, t.pc = base + 0x214c#64 → NgK [.x4, .x12, .x21] s t → t.readReg64 .x4 = a + 16#64 →
      sig ≤ 2 ^ 63 →
      SepWP (stage2WordsProgram base) tpc t
        ((a ↦₆₄ (numberWords (.int (-(sig : Int)))).1.toBitVec) ∗
          ((a + 8#64) ↦₆₄ (numberWords (.int (-(sig : Int)))).2.toBitVec) ∗ R) post) :
    SepWP (stage2WordsProgram base) tpc s ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post := by
  have hf0 := stage2_fetch base numr_decode_0x20d4
  have hf1 := stage2_fetch base numr_decode_0x20d8
  have hf2 := stage2_fetch base numr_decode_0x20dc
  have hf3 := stage2_fetch base numr_decode_0x20e0
  have hf4 := stage2_fetch base numr_decode_0x20e4
  have hf5 := stage2_fetch base numr_decode_0x20e8
  have hf6 := stage2_fetch base numr_decode_0x20ec
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step
  rw [show (9223372036854775808#64).ult (BitVec.ofNat 64 sig) = decide (2 ^ 63 < sig) from
    (by simp [BitVec.ult]; omega)]
  by_cases hb : 2 ^ 63 < sig
  · simp only [hb, decide_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) hb
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    wp_step; wp_step; wp_step; wp_step
    obtain ⟨e1, e2⟩ := ng_words_neg sig hsig
    rw [e1, e2] at k
    exact k _ (by simp) (by ng_gk_tac) (by regs_simp []) (by omega)

theorem ng_words_zero (neg : Bool) :
    (numberWords (.double (UInt64.ofNat (signBit neg)))).1.toBitVec = 7205759403792793600#64 ∧
    (numberWords (.double (UInt64.ofNat (signBit neg)))).2.toBitVec =
      (if neg then 1#64 else 0#64) <<< 63 := by
  cases neg <;> exact ⟨rfl, rfl⟩

/-- `.Lng_float_zero` (`0x2128`): `±0.0`. -/
theorem ng_zero_store {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 : BitVec 64) (R : SepProp) (neg : Bool)
    (hpc : s.pc = base + 0x2128#64) (hrun : s.status = .Running)
    (h4 : s.readReg64 .x4 = a) (h11 : s.readReg64 .x11 = (if neg then 1#64 else 0#64))
    (k : ∀ t, t.pc = base + 0x214c#64 → NgK [.x4, .x11, .x12] s t → t.readReg64 .x4 = a + 16#64 →
      SepWP (stage2WordsProgram base) tpc t
        ((a ↦₆₄ (numberWords (.double (UInt64.ofNat (signBit neg)))).1.toBitVec) ∗
          ((a + 8#64) ↦₆₄ (numberWords (.double (UInt64.ofNat (signBit neg)))).2.toBitVec) ∗ R)
        post) :
    SepWP (stage2WordsProgram base) tpc s ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post := by
  have hf0 := stage2_fetch base numr_decode_0x2128
  have hf1 := stage2_fetch base numr_decode_0x212c
  have hf2 := stage2_fetch base numr_decode_0x2130
  have hf3 := stage2_fetch base numr_decode_0x2134
  generalize stage2WordsProgram base = prog at *
  obtain ⟨e1, e2⟩ := ng_words_zero neg
  rw [e1, e2] at k
  wp_step; wp_step; wp_step; wp_step
  exact k _ (by simp) (by ng_gk_tac) (by regs_simp [])

theorem ng_toInt_ofInt (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (BitVec.ofInt 64 e).toInt = e := by
  rw [BitVec.toInt_ofInt]; simp [Int.bmod]; split <;> omega

theorem ng_cmn342 (x : BitVec 64) :
    ConditionHolds .LT (addsPState64 x 342#64) = x.slt (-342#64) := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]; bv_decide

theorem ng_slt342 (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (BitVec.ofInt 64 e).slt (-342#64) = decide (e < -342) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, ng_toInt_ofInt e h1 h2]
  rw [show (-342#64 : BitVec 64).toInt = -342 from rfl]

theorem ng_slt308 (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (308#64).slt (BitVec.ofInt 64 e) = decide (308 < e) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, ng_toInt_ofInt e h1 h2]
  rfl

/-- `.Lng_float` (`0x20f0`). -/
theorem ng_float_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (sig cnt : Nat) (e : Int)
    (hpc : s.pc = base + 0x20f0#64) (hrun : s.status = .Running)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig) (h22 : s.readReg64 .x22 = BitVec.ofInt 64 e)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 cnt)
    (hsig : sig < 2 ^ 64) (hcnt : cnt ≤ 20) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (kfb : ∀ t, t.pc = base + 0x2138#64 → NgK [] s t → 19 < cnt →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kzero : ∀ t, t.pc = base + 0x2128#64 → NgK [] s t → cnt ≤ 19 → (sig = 0 ∨ e < -342) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kbig : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → cnt ≤ 19 → sig ≠ 0 → ¬ e < -342 →
      308 < e → SepWP (stage2WordsProgram base) tpc t P post)
    (kel : ∀ t, t.pc = base + 0x2114#64 → NgK [.x10, .x14] s t → cnt ≤ 19 → sig ≠ 0 →
      ¬ e < -342 → ¬ 308 < e → t.readReg64 .x14 = BitVec.ofNat 64 sig →
      t.readReg64 .x10 = BitVec.ofInt 64 e →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x20f0
  have hf1 := stage2_fetch base numr_decode_0x20f4
  have hf2 := stage2_fetch base numr_decode_0x20f8
  have hf3 := stage2_fetch base numr_decode_0x20fc
  have hf4 := stage2_fetch base numr_decode_0x2100
  have hf5 := stage2_fetch base numr_decode_0x2104
  have hf6 := stage2_fetch base numr_decode_0x2108
  have hf7 := stage2_fetch base numr_decode_0x210c
  have hf8 := stage2_fetch base numr_decode_0x2110
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step
  rw [show (19#64).ult (BitVec.ofNat 64 cnt) = decide (19 < cnt) from (by simp [BitVec.ult]; omega)]
  by_cases hc : 19 < cnt
  · simp only [hc, decide_true, ite_true]
    exact kfb _ (by simp) (by ng_gk_tac) hc
  simp only [hc, decide_false, Bool.false_eq_true, ite_false]
  have hz : (BitVec.ofNat 64 sig == 0#64) = decide (sig = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega
  by_cases h0 : sig = 0
  · have hcz : (BitVec.ofNat 64 sig == 0#64) = true := by rw [hz]; simp [h0]
    wp_step
    exact kzero _ (by simp) (by ng_gk_tac) (by omega) (Or.inl h0)
  have hcz : (BitVec.ofNat 64 sig == 0#64) = false := by rw [hz]; simp [h0]
  wp_step; wp_step; wp_step
  rw [ng_cmn342, ng_slt342 e he1 he2]
  by_cases hl : e < -342
  · simp only [hl, decide_true, ite_true]
    exact kzero _ (by simp) (by ng_gk_tac) (by omega) (Or.inr hl)
  simp only [hl, decide_false, Bool.false_eq_true, ite_false]
  wp_step; wp_step
  rw [ng_slt308 e he1 he2]
  by_cases hg : 308 < e
  · simp only [hg, decide_true, ite_true]
    exact kbig _ (by simp) (by ng_gk_tac) (by omega) h0 hl hg
  simp only [hg, decide_false, Bool.false_eq_true, ite_false]
  wp_step; wp_step
  exact kel _ (by simp) (by ng_gk_tac) (by omega) h0 hl hg (by regs_simp []) (by regs_simp [])

end SimdJson.Stage2
