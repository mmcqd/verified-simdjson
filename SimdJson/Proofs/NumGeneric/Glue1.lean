import SimdJson.Proofs.NumGeneric.IntLoop

/-!
# `.Lnum_generic`: setup, `.Lng_end_int`, and the end of the integer digits (`0x1f2c`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem ng_ofNat_add_add (buf : BitVec 64) (a b : Nat) :
    buf + BitVec.ofNat 64 a + BitVec.ofNat 64 b = buf + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem ng_ofNat_sub_ofNat (buf : BitVec 64) (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    buf + BitVec.ofNat 64 a - (buf + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have : buf + BitVec.ofNat 64 a - (buf + BitVec.ofNat 64 b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
    bv_omega
  rw [this, BitVec.toNat_sub]; simp; omega

theorem ngFl_bit0 (f r o : Bool) : (ngFl f r o).getLsbD 0 = f := by
  cases f <;> cases r <;> cases o <;> rfl
theorem ngFl_bit1 (f r o : Bool) : (ngFl f r o).getLsbD 1 = r := by
  cases f <;> cases r <;> cases o <;> rfl
theorem ngFl_bit2 (f r o : Bool) : (ngFl f r o).getLsbD 2 = o := by
  cases f <;> cases r <;> cases o <;> rfl

/-- `0x1ec4`: `add x19, x0, x9; add x19, x19, x11; mov x20, x19; mov x21/x22/x23, #0;
    mov x14, #10`. -/
theorem ng_gen_setup {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (p m : Nat)
    (hpc : s.pc = base + 0x1ec4#64) (hrun : s.status = .Running)
    (h0 : s.readReg64 .x0 = buf) (h9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 m)
    (k : ∀ t, t.pc = base + 0x1ee0#64 → NgK [.x14, .x19, .x20, .x21, .x22, .x23] s t →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (p + m) →
      t.readReg64 .x20 = buf + BitVec.ofNat 64 (p + m) →
      t.readReg64 .x21 = BitVec.ofNat 64 0 → t.readReg64 .x22 = BitVec.ofInt 64 0 →
      t.readReg64 .x23 = BitVec.ofNat 64 0 → t.readReg64 .x14 = 10#64 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1ec4
  have hf1 := stage2_fetch base numr_decode_0x1ec8
  have hf2 := stage2_fetch base numr_decode_0x1ecc
  have hf3 := stage2_fetch base numr_decode_0x1ed0
  have hf4 := stage2_fetch base numr_decode_0x1ed4
  have hf5 := stage2_fetch base numr_decode_0x1ed8
  have hf6 := stage2_fetch base numr_decode_0x1edc
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  exact k _ (by simp) (by ng_gk_tac) (by regs_simp [h0, h9, h11, ng_ofNat_add_add])
    (by regs_simp [h0, h9, h11, ng_ofNat_add_add]) (by regs_simp []) (by regs_simp [])
    (by regs_simp []) (by regs_simp [])

/-- `.Lng_end_int` (`0x1f1c`): `tbz w15, #1, .Lng_fail; sub x13, x19, x20; cbz x13, .Lng_fail;
    b .Lng_checks`. -/
theorem ng_int_end_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j d0 : Nat) (f r o : Bool)
    (hpc : s.pc = base + 0x1f1c#64) (hrun : s.status = .Running)
    (h15 : s.readReg64 .x15 = ngFl f r o)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h20 : s.readReg64 .x20 = buf + BitVec.ofNat 64 d0) (hj : d0 ≤ j) (hj' : j < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x13] s t → (r = false ∨ j = d0) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x2088#64 → NgK [.x13] s t → r = true → j ≠ d0 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1f1c
  have hf1 := stage2_fetch base numr_decode_0x1f20
  have hf2 := stage2_fetch base numr_decode_0x1f24
  have hf3 := stage2_fetch base numr_decode_0x1f28
  generalize stage2WordsProgram base = prog at *
  wp_step
  rw [ngFl_bit1]
  cases r
  · simp only [beq_self_eq_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) (Or.inl rfl)
  · simp only [Bool.true_beq, Bool.false_eq_true, ite_false]
    wp_step
    rw [ng_ofNat_sub_ofNat buf j d0 hj hj']
    have hz : (BitVec.ofNat 64 (j - d0) == 0#64) = decide (j = d0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega
    by_cases hjd : j = d0
    · have hc : (BitVec.ofNat 64 (j - d0) == 0#64) = true := by rw [hz]; simp [hjd]
      wp_step
      exact kfail _ (by simp) (by ng_gk_tac) (Or.inr hjd)
    · have hc : (BitVec.ofNat 64 (j - d0) == 0#64) = false := by rw [hz]; simp [hjd]
      wp_step; wp_step
      exact kok _ (by simp) (by ng_gk_tac) rfl hjd

theorem ngFl_or1 (f r o : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (ngFl f r o))
      ||| 4294967297#64)) = ngFl true r o := by
  cases f <;> cases r <;> cases o <;> rfl

/-- The fraction's initial digit count, from the integer part (`genScan`'s `cnt`). -/
def ng_cnt0 (len sig : Nat) : Nat := if 19 < len then 20 else if sig == 0 then 0 else len

theorem ng_byte_beq32 (u : UInt8) (c : Nat) (hc : c < 256) :
    (BitVec.zeroExtend 32 u.toBitVec == BitVec.ofNat 32 c) = decide (u.toNat = c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp; omega

/-- `0x1f2c`: `sub x13, x19, x20; cbz x13, .Lng_fail; cmp x21, #0; csel x23, xzr, x13, eq;
    cmp x13, #19; b.ls 21f; mov x23, #20; 21: cmp w10, #'.'; b.ne 4f; orr w15, w15, #1;
    add x19, x19, #1; mov x13, x19`. -/
theorem ng_int_stop_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j d0 sig : Nat) (u : UInt8)
    (r o : Bool)
    (hpc : s.pc = base + 0x1f2c#64) (hrun : s.status = .Running)
    (h15 : s.readReg64 .x15 = ngFl false r o)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h20 : s.readReg64 .x20 = buf + BitVec.ofNat 64 d0)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig)
    (h10 : s.readReg64 .x10 = u.toBitVec.zeroExtend 64)
    (hj : d0 ≤ j) (hj' : j < 2 ^ 64) (hsig : sig < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x13] s t → j = d0 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kdot : ∀ t, t.pc = base + 0x1f5c#64 → NgK [.x13, .x15, .x19, .x23] s t → j ≠ d0 →
      u.toNat = 0x2e → t.readReg64 .x15 = ngFl true r o →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (j + 1) →
      t.readReg64 .x13 = buf + BitVec.ofNat 64 (j + 1) →
      t.readReg64 .x23 = BitVec.ofNat 64 (ng_cnt0 (j - d0) sig) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (knodot : ∀ t, t.pc = base + 0x1fd0#64 → NgK [.x13, .x23] s t → j ≠ d0 →
      u.toNat ≠ 0x2e → t.readReg64 .x23 = BitVec.ofNat 64 (ng_cnt0 (j - d0) sig) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1f2c
  have hf1 := stage2_fetch base numr_decode_0x1f30
  have hf2 := stage2_fetch base numr_decode_0x1f34
  have hf3 := stage2_fetch base numr_decode_0x1f38
  have hf4 := stage2_fetch base numr_decode_0x1f3c
  have hf5 := stage2_fetch base numr_decode_0x1f40
  have hf6 := stage2_fetch base numr_decode_0x1f44
  have hf7 := stage2_fetch base numr_decode_0x1f48
  have hf8 := stage2_fetch base numr_decode_0x1f4c
  have hf9 := stage2_fetch base numr_decode_0x1f50
  have hf10 := stage2_fetch base numr_decode_0x1f54
  have hf11 := stage2_fetch base numr_decode_0x1f58
  generalize stage2WordsProgram base = prog at *
  wp_step
  rw [ng_ofNat_sub_ofNat buf j d0 hj hj']
  have hz : (BitVec.ofNat 64 (j - d0) == 0#64) = decide (j = d0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega
  by_cases hjd : j = d0
  · have hc : (BitVec.ofNat 64 (j - d0) == 0#64) = true := by rw [hz]; simp [hjd]
    wp_step
    exact kfail _ (by simp) (by ng_gk_tac) hjd
  have hc : (BitVec.ofNat 64 (j - d0) == 0#64) = false := by rw [hz]; simp [hjd]
  wp_step; wp_step; wp_step; wp_step; wp_step
  have hs0 : (BitVec.ofNat 64 sig == 0#64) = decide (sig = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega
  have hle : (BitVec.ofNat 64 (j - d0)).ule 19#64 = decide (j - d0 ≤ 19) := by
    simp [BitVec.ule]; omega
  rw [hs0, hle]
  have hdot := ng_byte_beq32 u 46 (by decide)
  -- the count, in both branches of `b.ls`
  have key : ∀ (t : State), t.pc = base + 0x1f48#64 → NgK [.x13, .x23] s t →
      t.readReg64 .x23 = BitVec.ofNat 64 (ng_cnt0 (j - d0) sig) →
      t.readReg64 .x10 = u.toBitVec.zeroExtend 64 → t.readReg64 .x19 = buf + BitVec.ofNat 64 j →
      t.readReg64 .x15 = ngFl false r o →
      SepWP prog tpc t P post := by
    intro t hpct hk h23 h10' h19' h15'
    have hrunt := hk.run
    wp_step
    wp_step
    simp only [bne, hdot]
    by_cases hu : u.toNat = 46
    · simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      wp_step; wp_step; wp_step
      refine kdot _ (by simp) (NgK.trans (hk.mono (by intro r hr; simp at hr ⊢; rcases hr with h | h <;> simp [h]))
        (by ng_gk_tac)) hjd hu ?_ ?_ ?_ ?_
      · regs_simp [h15']
        rw [ngFl_or1]
      · regs_simp [h19', ng_addr_succ]
      · regs_simp [h19', ng_addr_succ]
      · regs_simp [h23]
    · simp only [hu, decide_false, Bool.not_false, ite_true]
      exact knodot _ (by simp) (hk.trans (by ng_gk_tac)) hjd hu (by regs_simp [h23])
  by_cases hl : j - d0 ≤ 19
  · simp only [hl, decide_true, ite_true]
    refine key _ (by simp) (by ng_gk_tac) ?_ (by regs_simp [h10]) (by regs_simp [h19])
      (by regs_simp [h15])
    regs_simp []
    unfold ng_cnt0
    simp only [show ¬ 19 < j - d0 by omega, ite_false]
    by_cases h0 : sig = 0 <;> simp [h0]
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false]
    wp_step
    refine key _ (by simp) (by ng_gk_tac) ?_ (by regs_simp [h10]) (by regs_simp [h19])
      (by regs_simp [h15])
    regs_simp []
    unfold ng_cnt0
    simp only [show 19 < j - d0 by omega, ite_true]

end SimdJson.Stage2
