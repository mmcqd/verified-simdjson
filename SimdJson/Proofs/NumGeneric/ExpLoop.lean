import SimdJson.Proofs.NumGeneric.IntLoop

/-!
# `.Lnum_generic`: the exponent-digit loop (`51:`, `0x2014`–`0x2040`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input inputOf byte digitVal expDigits)

set_option linter.literalFetch false

theorem ng_exp_iter {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (n i a : Nat) (u : UInt8)
    (hpc : s.pc = base + 0x2014#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 i)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 n)
    (h12 : s.readReg64 .x12 = BitVec.ofNat 64 a)
    (h14 : s.readReg64 .x14 = BitVec.ofNat 64 1000000000000000)
    (hi : i < n) (hnw : buf.toNat + n < 2 ^ 64) (ha : a < 10 ^ 16)
    (hload : SepLoad8 (buf + BitVec.ofNat 64 i) P u.toBitVec)
    (kstop : ∀ t, t.pc = base + 0x2064#64 → NgK [.x10] s t → isDigit u = false →
      t.readVReg128 4#5 = s.readVReg128 4#5 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (knext : ∀ t, t.pc = base + 0x2014#64 → NgK [.x10, .x12, .x19] s t →
      isDigit u = true → t.readVReg128 4#5 = s.readVReg128 4#5 →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (i + 1) →
      t.readReg64 .x12 = BitVec.ofNat 64 (if a < 10 ^ 15 then a * 10 + digitVal u else a) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2014
  have hf1 := stage2_fetch base numr_decode_0x2018
  have hf2 := stage2_fetch base numr_decode_0x201c
  have hf3 := stage2_fetch base numr_decode_0x2020
  have hf4 := stage2_fetch base numr_decode_0x2024
  have hf5 := stage2_fetch base numr_decode_0x2028
  have hf6 := stage2_fetch base numr_decode_0x202c
  have hf7 := stage2_fetch base numr_decode_0x2030
  have hf8 := stage2_fetch base numr_decode_0x2034
  have hf9 := stage2_fetch base numr_decode_0x2038
  have hf10 := stage2_fetch base numr_decode_0x203c
  have hf11 := stage2_fetch base numr_decode_0x2040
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
    exact kstop _ (by simp) (by ng_gk_tac) hd (by simp)
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ng_digit_val u hd]
    have hdv : digitVal u < 10 := by
      rw [ng_isDigit_toNat] at hd; simp at hd; simp only [digitVal]; omega
    wp_step; wp_step
    have hc : (BitVec.ofNat 64 1000000000000000).ule (BitVec.ofNat 64 a) =
        decide (10 ^ 15 ≤ a) := by simp [BitVec.ule]; omega
    rw [hc]
    by_cases hlt : a < 10 ^ 15
    · simp only [show decide (10 ^ 15 ≤ a) = false by simp; omega, Bool.false_eq_true, ite_false]
      wp_step; wp_step; wp_step; wp_step
      refine knext _ (by simp) (by ng_gk_tac) hd (by simp) (by regs_simp [h19, ng_addr_succ]) ?_
      regs_simp [h12]
      simp only [hlt, ite_true]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    · simp only [show decide (10 ^ 15 ≤ a) = true by simp; omega, ite_true]
      wp_step; wp_step
      refine knext _ (by simp) (by ng_gk_tac) hd (by simp) (by regs_simp [h19, ng_addr_succ]) ?_
      regs_simp [h12]
      simp [hlt]

theorem ng_expDigits_inv (inp : Input) (fuel i a : Nat) (ha : a < 10 ^ 16) :
    i ≤ (expDigits inp fuel i a).1 ∧ (expDigits inp fuel i a).1 ≤ i + fuel ∧
      (expDigits inp fuel i a).2 < 10 ^ 16 := by
  induction fuel generalizing i a with
  | zero => simp [expDigits]; omega
  | succ fuel ih =>
    unfold expDigits
    split
    · rename_i h
      have hd : isDigit (byte inp i) = true := by simp at h; exact h.2
      have hdv : digitVal (byte inp i) < 10 := by
        have := ng_isDigit_toNat (byte inp i); rw [hd] at this; simp at this
        simp only [digitVal]; omega
      have := ih (i + 1) (if a < 10 ^ 15 then a * 10 + digitVal (byte inp i) else a)
        (by split <;> omega)
      omega
    · simp; omega

/-- `51:` at the end of the input: `b.hs .Lng_end_exp_val`. -/
theorem ng_exp_end {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (x : BitVec 64)
    (hpc : s.pc = base + 0x2014#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = x) (h1 : s.readReg64 .x1 = x)
    (k : ∀ t, t.pc = base + 0x2044#64 → NgK [] s t → t.readVReg128 4#5 = s.readVReg128 4#5 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2014
  have hf1 := stage2_fetch base numr_decode_0x2018
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  exact k _ (by simp) (by ng_gk_tac) (by simp)

/-- **The exponent-digit loop** `51:` from position `i`, computing `expDigits`. -/
theorem ng_exp_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (inp : Input) (base : BitVec 64) (P : SepProp) (buf : BitVec 64)
    (hnw : buf.toNat + inp.bytes.size < 2 ^ 64)
    (hload : ∀ j, j < inp.bytes.size → SepLoad8 (buf + BitVec.ofNat 64 j) P (byte inp j).toBitVec) :
    ∀ (fuel i a : Nat) (s : State), i + fuel = inp.bytes.size → a < 10 ^ 16 →
    s.pc = base + 0x2014#64 → s.status = .Running →
    s.readReg64 .x19 = buf + BitVec.ofNat 64 i →
    s.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size →
    s.readReg64 .x12 = BitVec.ofNat 64 a →
    s.readReg64 .x14 = BitVec.ofNat 64 1000000000000000 →
    (∀ t, NgK [.x10, .x12, .x19] s t → t.readVReg128 4#5 = s.readVReg128 4#5 →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (expDigits inp fuel i a).1 →
      t.readReg64 .x12 = BitVec.ofNat 64 (expDigits inp fuel i a).2 →
      ((expDigits inp fuel i a).1 = inp.bytes.size ∧ t.pc = base + 0x2044#64) ∨
      ((expDigits inp fuel i a).1 < inp.bytes.size ∧
        isDigit (byte inp (expDigits inp fuel i a).1) = false ∧ t.pc = base + 0x2064#64) →
      SepWP (stage2WordsProgram base) tpc t P post) →
    SepWP (stage2WordsProgram base) tpc s P post := by
  intro fuel
  induction fuel with
  | zero =>
    intro i a s hi ha hpc hrun h19 h1 h12 h14 k
    have hi' : i = inp.bytes.size := by omega
    subst hi'
    refine ng_exp_end base s P _ hpc hrun h19 h1 ?_
    intro t hpct hk hv4
    have hg : expDigits inp 0 inp.bytes.size a = (inp.bytes.size, a) := rfl
    rw [hg] at k
    exact k t (hk.mono (by simp)) hv4 ((hk.regs .x19 (by simp)).trans h19)
      ((hk.regs .x12 (by simp)).trans h12) (Or.inl ⟨rfl, hpct⟩)
  | succ fuel ih =>
    intro i a s hi ha hpc hrun h19 h1 h12 h14 k
    have hlt : i < inp.bytes.size := by omega
    refine ng_exp_iter base s P buf inp.bytes.size i a (byte inp i) hpc hrun h19 h1 h12 h14
      hlt hnw ha (hload i hlt) ?_ ?_
    · intro t hpct hk hd hv4
      have hg : expDigits inp (fuel + 1) i a = (i, a) := by simp [expDigits, hd]
      rw [hg] at k
      exact k t (hk.mono (by simp)) hv4 ((hk.regs .x19 (by simp)).trans h19)
        ((hk.regs .x12 (by simp)).trans h12) (Or.inr ⟨hlt, hd, hpct⟩)
    · intro t hpct hk hd hv4 h19' h12'
      have hg : expDigits inp (fuel + 1) i a = expDigits inp fuel (i + 1)
          (if a < 10 ^ 15 then a * 10 + digitVal (byte inp i) else a) := by
        conv => lhs; unfold expDigits
        simp [hlt, hd]
      rw [hg] at k
      have hdv : digitVal (byte inp i) < 10 := by
        have := ng_isDigit_toNat (byte inp i); rw [hd] at this; simp at this
        simp only [digitVal]; omega
      refine ih (i + 1) _ t (by omega) (by split <;> omega) hpct hk.run h19'
        ((hk.regs .x1 (by simp)).trans h1) h12' ((hk.regs .x14 (by simp)).trans h14) ?_
      intro t' hk' hv4' a b c
      exact k t' (hk.trans hk') (hv4'.trans hv4) a b c

end SimdJson.Stage2
