import SimdJson.Proofs.NumGeneric.Glue3

/-!
# `.Lnum_generic`: `.Lng_checks` and the kinds of number (`7:`, `8:`, `.Lng_float`,
  `.Lng_float_zero`), at the code level
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem ng_u8_beq_toNat (u : UInt8) (c : Nat) (hc : c < 256) :
    (u == UInt8.ofNat c) = decide (u.toNat = c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; subst h; simp; omega
  · intro h; apply UInt8.toNat_inj.mp; simp; omega

theorem ng_digit_cond_ls (u : UInt8) :
    (u.toBitVec.zeroExtend 32 - 48#32).ule 9#32 = isDigit u := by
  rw [ng_isDigit_toNat]
  have hu := u.toNat_lt
  simp only [BitVec.ule, BitVec.toNat_sub, BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  by_cases h : 48 ≤ u.toNat ∧ u.toNat ≤ 57
  · simp only [h, decide_true]; simp; omega
  · simp only [h, decide_false]; simp; omega

/-- `.Lng_checks` (`0x2088`): a leading `0` followed by another digit is rejected. -/
theorem ng_chk_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (n d0 : Nat) (u0 u1 : UInt8)
    (hpc : s.pc = base + 0x2088#64) (hrun : s.status = .Running)
    (h20 : s.readReg64 .x20 = buf + BitVec.ofNat 64 d0)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 n)
    (hd0 : d0 < n) (hnw : buf.toNat + n < 2 ^ 64)
    (hload0 : SepLoad8 (buf + BitVec.ofNat 64 d0) P u0.toBitVec)
    (hload1 : d0 + 1 < n → SepLoad8 (buf + BitVec.ofNat 64 (d0 + 1)) P u1.toBitVec)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x12, .x13] s t →
      (u0 == 0x30 && decide (d0 + 1 < n) && isDigit u1) = true →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x20b0#64 → NgK [.x12, .x13] s t →
      (u0 == 0x30 && decide (d0 + 1 < n) && isDigit u1) = false →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2088
  have hf1 := stage2_fetch base numr_decode_0x208c
  have hf2 := stage2_fetch base numr_decode_0x2090
  have hf3 := stage2_fetch base numr_decode_0x2094
  have hf4 := stage2_fetch base numr_decode_0x2098
  have hf5 := stage2_fetch base numr_decode_0x209c
  have hf6 := stage2_fetch base numr_decode_0x20a0
  have hf7 := stage2_fetch base numr_decode_0x20a4
  have hf8 := stage2_fetch base numr_decode_0x20a8
  have hf9 := stage2_fetch base numr_decode_0x20ac
  generalize stage2WordsProgram base = prog at *
  refine ng_gen_step_ldrb hpc hrun hf0 h20 hload0 rfl ?_
  wp_step; wp_step
  simp only [bne, ng_byte_beq32 u0 48 (by decide)]
  have hz : (u0 == 0x30) = decide (u0.toNat = 48) := ng_u8_beq_toNat u0 48 (by decide)
  by_cases h0 : u0.toNat = 48
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    wp_step; wp_step; wp_step
    rw [show buf + BitVec.ofNat 64 d0 + 1#64 = buf + BitVec.ofNat 64 (d0 + 1) from ng_addr_succ _ _,
      ng_addr_ule buf (d0 + 1) n hnw (by omega)]
    by_cases h1 : d0 + 1 < n
    · simp only [show decide (n ≤ d0 + 1) = false from (by simp; omega), Bool.false_eq_true,
        ite_false]
      refine ng_gen_step_ldrb (by simp) (by simp [hrun]) hf6 (by regs_simp []) (hload1 h1) rfl ?_
      wp_step; wp_step; wp_step
      rw [ng_digit_cond_ls u1]
      cases hd1 : isDigit u1
      · simp only [Bool.false_eq_true, ite_false]
        exact kok _ (by simp) (by ng_gk_tac) (by simp [hd1])
      · simp only [ite_true]
        exact kfail _ (by simp) (by ng_gk_tac) (by simp [hz, h0, h1, hd1])
    · simp only [show decide (n ≤ d0 + 1) = true from (by simp; omega), ite_true]
      exact kok _ (by simp) (by ng_gk_tac) (by simp [hz, h0, h1])
  · simp only [h0, decide_false, Bool.not_false, ite_true]
    exact kok _ (by simp) (by ng_gk_tac) (by simp [hz, h0])

/-- `7:` (`0x20b0`): `tbnz w15, #0, .Lng_float; tbnz w15, #2, .Lng_fail; cbnz w11, 8f`. -/
theorem ng_kind_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (f r o neg : Bool)
    (hpc : s.pc = base + 0x20b0#64) (hrun : s.status = .Running)
    (h15 : s.readReg64 .x15 = ngFl f r o)
    (h11 : s.readReg64 .x11 = (if neg then 1#64 else 0#64))
    (kfloat : ∀ t, t.pc = base + 0x20f0#64 → NgK [] s t → f = true →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kovf : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → f = false → o = true →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kneg : ∀ t, t.pc = base + 0x20d4#64 → NgK [] s t → f = false → o = false → neg = true →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kpos : ∀ t, t.pc = base + 0x20bc#64 → NgK [] s t → f = false → o = false → neg = false →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x20b0
  have hf1 := stage2_fetch base numr_decode_0x20b4
  have hf2 := stage2_fetch base numr_decode_0x20b8
  generalize stage2WordsProgram base = prog at *
  wp_step
  rw [ngFl_bit0]
  cases f
  · rw [if_neg (by decide)]
    wp_step
    rw [ngFl_bit2]
    cases o
    · rw [if_neg (by decide)]
      cases neg
      · have hc : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) == 0#64) = true := rfl
        simp only [Bool.false_eq_true, ite_false] at h11
        wp_step
        exact kpos _ (by simp) (by ng_gk_tac) rfl rfl rfl
      · have hc : (BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : BitVec 64)) == 0#64) = false := rfl
        simp only [ite_true] at h11
        wp_step
        exact kneg _ (by simp) (by ng_gk_tac) rfl rfl rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact kovf _ (by simp) (by ng_gk_tac) rfl rfl
  · simp only [beq_self_eq_true, ↓reduceIte]
    exact kfloat _ (by simp) (by ng_gk_tac) rfl

end SimdJson.Stage2
