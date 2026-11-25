import SimdJson.Proofs.NumGeneric.Glue2

/-!
# `.Lnum_generic`: the two exponent endings (`.Lng_end_exp_val`, `.Lng_exp_done_val`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane64)

set_option linter.literalFetch false

theorem ng_lane64_negV (b : Bool) : lane64 (ng_negV b) 0 = (if b then 1#64 else 0#64) := by
  cases b <;> rfl

theorem ng_fe_add (fe : Int) (a : Nat) (neg : Bool) (ha : a < 2 ^ 64) :
    BitVec.ofInt 64 fe + (if (if neg then 1#64 else 0#64) == 0#64 then BitVec.ofNat 64 a
      else -BitVec.ofNat 64 a) = BitVec.ofInt 64 (if neg then fe - a else fe + a) := by
  cases neg
  · simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
    rw [show BitVec.ofNat 64 a = BitVec.ofInt 64 (a : Int) by
      apply BitVec.eq_of_toNat_eq; simp, BitVec.ofInt_add]
  · simp only [ite_true, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ite_false]
    have hn : -BitVec.ofNat 64 a = BitVec.ofInt 64 (-(a : Int)) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_neg, BitVec.toNat_ofInt]
      omega
    rw [hn, ← BitVec.ofInt_add, Int.sub_eq_add_neg]

/-- `.Lng_end_exp_val` (`0x2044`). -/
theorem ng_exp_end_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j es a : Nat) (fe : Int)
    (f r o neg : Bool)
    (hpc : s.pc = base + 0x2044#64) (hrun : s.status = .Running)
    (h15 : s.readReg64 .x15 = ngFl f r o)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h13 : s.readReg64 .x13 = buf + BitVec.ofNat 64 es)
    (h12 : s.readReg64 .x12 = BitVec.ofNat 64 a) (h22 : s.readReg64 .x22 = BitVec.ofInt 64 fe)
    (hv4 : s.readVReg128 4#5 = ng_negV neg)
    (hnw : buf.toNat + j < 2 ^ 64) (hnw' : buf.toNat + es < 2 ^ 64) (ha : a < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → (r = false ∨ j = es) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x2088#64 → NgK [.x12, .x14, .x22] s t → r = true → j ≠ es →
      t.readReg64 .x22 = BitVec.ofInt 64 (if neg then fe - a else fe + a) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2044
  have hf1 := stage2_fetch base numr_decode_0x2048
  have hf2 := stage2_fetch base numr_decode_0x204c
  have hf3 := stage2_fetch base numr_decode_0x2050
  have hf4 := stage2_fetch base numr_decode_0x2054
  have hf5 := stage2_fetch base numr_decode_0x2058
  have hf6 := stage2_fetch base numr_decode_0x205c
  have hf7 := stage2_fetch base numr_decode_0x2060
  generalize stage2WordsProgram base = prog at *
  wp_step
  rw [ngFl_bit1]
  cases r
  · simp only [beq_self_eq_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) (Or.inl rfl)
  · simp only [Bool.true_beq, Bool.false_eq_true, ite_false]
    wp_step
    wp_step
    rw [ng_addr_beq buf j es hnw hnw']
    by_cases hji : j = es
    · simp only [hji, decide_true, ite_true]
      exact kfail _ (by simp) (by ng_gk_tac) (Or.inr hji)
    · simp only [hji, decide_false, Bool.false_eq_true, ite_false]
      refine step_fmovXD_at (a := ng_negV neg) (by simp) (by simp [hrun]) hf3 rfl (by simp [hv4]) rfl ?_
      wp_step; wp_step; wp_step; wp_step
      rw [ng_lane64_negV, ng_fe_add fe a neg ha]
      exact kok _ (by simp) (by ng_gk_tac) rfl hji (by regs_simp [])

/-- `.Lng_exp_done_val` (`0x2064`): then `ldrb w10, [x19]` and on to `6:`. -/
theorem ng_exp_stop_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j es a : Nat) (fe : Int)
    (neg : Bool) (u : UInt8)
    (hpc : s.pc = base + 0x2064#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h13 : s.readReg64 .x13 = buf + BitVec.ofNat 64 es)
    (h12 : s.readReg64 .x12 = BitVec.ofNat 64 a) (h22 : s.readReg64 .x22 = BitVec.ofInt 64 fe)
    (hv4 : s.readVReg128 4#5 = ng_negV neg)
    (hnw : buf.toNat + j < 2 ^ 64) (hnw' : buf.toNat + es < 2 ^ 64) (ha : a < 2 ^ 64)
    (hload : SepLoad8 (buf + BitVec.ofNat 64 j) P u.toBitVec)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → j = es →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x2080#64 → NgK [.x10, .x12, .x14, .x22] s t → j ≠ es →
      t.readReg64 .x22 = BitVec.ofInt 64 (if neg then fe - a else fe + a) →
      t.readReg64 .x10 = u.toBitVec.zeroExtend 64 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2064
  have hf1 := stage2_fetch base numr_decode_0x2068
  have hf2 := stage2_fetch base numr_decode_0x206c
  have hf3 := stage2_fetch base numr_decode_0x2070
  have hf4 := stage2_fetch base numr_decode_0x2074
  have hf5 := stage2_fetch base numr_decode_0x2078
  have hf6 := stage2_fetch base numr_decode_0x207c
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  rw [ng_addr_beq buf j es hnw hnw']
  by_cases hji : j = es
  · simp only [hji, decide_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) hji
  · simp only [hji, decide_false, Bool.false_eq_true, ite_false]
    refine step_fmovXD_at (a := ng_negV neg) (by simp) (by simp [hrun]) hf2 rfl (by simp [hv4]) rfl ?_
    wp_step; wp_step; wp_step
    refine ng_gen_step_ldrb (by simp) (by simp [hrun]) hf6 (by regs_simp [h19]) hload rfl ?_
    rw [ng_lane64_negV, ng_fe_add fe a neg ha]
    exact kok _ (by simp) (by ng_gk_tac) hji (by regs_simp []) (by regs_simp [])

end SimdJson.Stage2
