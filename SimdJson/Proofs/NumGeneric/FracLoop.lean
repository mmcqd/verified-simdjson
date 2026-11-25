import SimdJson.Proofs.NumGeneric.IntLoop

/-!
# `.Lnum_generic`: the fraction-digit loop (`3:`, `0x1f5c`–`0x1fb4`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input inputOf byte digitVal genFrac)

set_option linter.literalFetch false

/-- One digit of `genFrac`. -/
def ng_fracStep (sig : Nat) (fe : Int) (cnt d : Nat) : Nat × Int × Nat :=
  if 19 ≤ cnt then (sig, fe, if d == 0 then cnt else 20)
  else if cnt == 0 then (if d == 0 then (sig, fe - 1, 0) else (d, fe - 1, 1))
  else ((sig * 10 + d) % 2 ^ 64, fe - 1, cnt + 1)

theorem ng_ofInt_sub_one (fe : Int) : BitVec.ofInt 64 fe - 1#64 = BitVec.ofInt 64 (fe - 1) := by
  apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem ng_trunc_zero (d : Nat) (hd : d < 10) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) == 0#64) = decide (d = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega

theorem ng_frac_iter {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (n i sig cnt : Nat) (fe : Int)
    (u : UInt8)
    (hpc : s.pc = base + 0x1f5c#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 i)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 n)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sig)
    (h22 : s.readReg64 .x22 = BitVec.ofInt 64 fe)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 cnt)
    (h14 : s.readReg64 .x14 = 10#64)
    (hi : i < n) (hnw : buf.toNat + n < 2 ^ 64) (hsig : sig < 2 ^ 64) (hcnt : cnt ≤ 20)
    (hload : SepLoad8 (buf + BitVec.ofNat 64 i) P u.toBitVec)
    (kstop : ∀ t, t.pc = base + 0x1fc8#64 → NgK [.x10, .x12] s t → isDigit u = false →
      t.readReg64 .x10 = u.toBitVec.zeroExtend 64 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (knext : ∀ t, t.pc = base + 0x1f5c#64 → NgK [.x10, .x12, .x19, .x21, .x22, .x23] s t →
      isDigit u = true →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (i + 1) →
      t.readReg64 .x21 = BitVec.ofNat 64 (ng_fracStep sig fe cnt (digitVal u)).1 →
      t.readReg64 .x22 = BitVec.ofInt 64 (ng_fracStep sig fe cnt (digitVal u)).2.1 →
      t.readReg64 .x23 = BitVec.ofNat 64 (ng_fracStep sig fe cnt (digitVal u)).2.2 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1f5c
  have hf1 := stage2_fetch base numr_decode_0x1f60
  have hf2 := stage2_fetch base numr_decode_0x1f64
  have hf3 := stage2_fetch base numr_decode_0x1f68
  have hf4 := stage2_fetch base numr_decode_0x1f6c
  have hf5 := stage2_fetch base numr_decode_0x1f70
  have hf6 := stage2_fetch base numr_decode_0x1f74
  have hf7 := stage2_fetch base numr_decode_0x1f78
  have hf8 := stage2_fetch base numr_decode_0x1f7c
  have hf9 := stage2_fetch base numr_decode_0x1f80
  have hf10 := stage2_fetch base numr_decode_0x1f84
  have hf11 := stage2_fetch base numr_decode_0x1f88
  have hf12 := stage2_fetch base numr_decode_0x1f8c
  have hf13 := stage2_fetch base numr_decode_0x1f90
  have hf14 := stage2_fetch base numr_decode_0x1f94
  have hf15 := stage2_fetch base numr_decode_0x1f98
  have hf16 := stage2_fetch base numr_decode_0x1f9c
  have hf17 := stage2_fetch base numr_decode_0x1fa0
  have hf18 := stage2_fetch base numr_decode_0x1fa4
  have hf19 := stage2_fetch base numr_decode_0x1fa8
  have hf20 := stage2_fetch base numr_decode_0x1fac
  have hf21 := stage2_fetch base numr_decode_0x1fb0
  have hf22 := stage2_fetch base numr_decode_0x1fb4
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
    have hdv : digitVal u < 10 := by
      rw [ng_isDigit_toNat] at hd; simp at hd; simp only [digitVal]; omega
    have hz := ng_trunc_zero _ hdv
    wp_step; wp_step
    have hc : (19#64).ule (BitVec.ofNat 64 cnt) = decide (19 ≤ cnt) := by simp [BitVec.ule]; omega
    rw [hc]
    by_cases h19c : 19 ≤ cnt
    · simp only [h19c, decide_true, ite_true]
      by_cases hd0 : digitVal u = 0
      · have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (digitVal u))) ==
            0#64) = true := by rw [hz]; simp [hd0]
        wp_step; wp_step; wp_step
        have hfs : ng_fracStep sig fe cnt (digitVal u) = (sig, fe, cnt) := by simp [ng_fracStep, h19c, hd0]
        rw [hfs] at knext
        exact knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) (by regs_simp [h21])
          (by regs_simp [h22]) (by regs_simp [h23])
      · have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (digitVal u))) ==
            0#64) = false := by rw [hz]; simp [hd0]
        wp_step; wp_step; wp_step; wp_step
        have hfs : ng_fracStep sig fe cnt (digitVal u) = (sig, fe, 20) := by simp [ng_fracStep, h19c, hd0]
        rw [hfs] at knext
        exact knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) (by regs_simp [h21])
          (by regs_simp [h22]) (by regs_simp [])
    · simp only [h19c, decide_false, Bool.false_eq_true, ite_false]
      wp_step
      have hcz : (BitVec.ofNat 64 cnt == 0#64) = decide (cnt = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]; simp; omega
      rw [hcz]
      by_cases hc0 : cnt = 0
      · simp only [hc0, decide_true, not_true_eq_false, ite_false]
        wp_step
        by_cases hd0 : digitVal u = 0
        · have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (digitVal u))) ==
              0#64) = true := by rw [hz]; simp [hd0]
          wp_step; wp_step; wp_step
          have hfs : ng_fracStep sig fe cnt (digitVal u) = (sig, fe - 1, 0) := by
            simp [ng_fracStep, h19c, hd0, hc0]
          rw [hfs] at knext
          exact knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) (by regs_simp [h21])
            (by regs_simp [h22, ng_ofInt_sub_one]) (by regs_simp [h23, hc0])
        · have hcond : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (digitVal u))) ==
              0#64) = false := by rw [hz]; simp [hd0]
          wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
          have hfs : ng_fracStep sig fe cnt (digitVal u) = (digitVal u, fe - 1, 1) := by
            simp [ng_fracStep, h19c, hd0, hc0]
          rw [hfs] at knext
          exact knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) (by regs_simp [])
            (by regs_simp [h22, ng_ofInt_sub_one]) (by regs_simp [])
      · simp only [hc0, decide_false, Bool.false_eq_true, not_false_eq_true, ite_true]
        wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
        have hfs : ng_fracStep sig fe cnt (digitVal u) =
            ((sig * 10 + digitVal u) % 2 ^ 64, fe - 1, cnt + 1) := by
          simp [ng_fracStep, h19c, hc0]
        rw [hfs] at knext
        refine knext _ (by simp) (by ng_gk_tac) hd (by regs_simp [h19, ng_addr_succ]) ?_
          (by regs_simp [h22, ng_ofInt_sub_one]) ?_
        · regs_simp [h21, h14]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_mul]
        · regs_simp [h23]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add]

theorem ng_genFrac_succ_digit (inp : Input) (fuel i sig : Nat) (fe : Int) (cnt : Nat)
    (hi : i < inp.bytes.size) (hd : isDigit (byte inp i) = true) :
    genFrac inp (fuel + 1) i sig fe cnt =
      genFrac inp fuel (i + 1) (ng_fracStep sig fe cnt (digitVal (byte inp i))).1
        (ng_fracStep sig fe cnt (digitVal (byte inp i))).2.1
        (ng_fracStep sig fe cnt (digitVal (byte inp i))).2.2 := by
  conv => lhs; unfold genFrac
  simp only [hi, hd, decide_true, Bool.and_self, ite_true]
  unfold ng_fracStep
  by_cases h1 : 19 ≤ cnt
  · simp only [h1, ite_true]
  · simp only [h1, ite_false]
    by_cases h2 : cnt = 0
    · subst h2
      by_cases h3 : digitVal (byte inp i) = 0 <;> simp [h3]
    · simp [h2]

theorem ng_genFrac_succ_stop (inp : Input) (fuel i sig : Nat) (fe : Int) (cnt : Nat)
    (hd : isDigit (byte inp i) = false) :
    genFrac inp (fuel + 1) i sig fe cnt = (i, sig, fe, cnt) := by
  unfold genFrac; simp [hd]

theorem ng_fracStep_inv (sig : Nat) (fe : Int) (cnt d : Nat) (hsig : sig < 2 ^ 64) (hc : cnt ≤ 20)
    (hd : d < 10) :
    (ng_fracStep sig fe cnt d).1 < 2 ^ 64 ∧ (ng_fracStep sig fe cnt d).2.2 ≤ 20 ∧
      fe - 1 ≤ (ng_fracStep sig fe cnt d).2.1 ∧ (ng_fracStep sig fe cnt d).2.1 ≤ fe := by
  unfold ng_fracStep
  by_cases h1 : 19 ≤ cnt
  · simp only [h1, ite_true]; split <;> omega
  · simp only [h1, ite_false]
    by_cases h2 : cnt = 0
    · subst h2; by_cases h3 : d = 0 <;> simp [h3] <;> omega
    · simp only [h2, beq_iff_eq, ite_false]
      refine ⟨Nat.mod_lt _ (by decide), by omega, by omega, by omega⟩

theorem ng_genFrac_inv (inp : Input) (fuel i sig : Nat) (fe : Int) (cnt : Nat) (hsig : sig < 2 ^ 64)
    (hc : cnt ≤ 20) :
    i ≤ (genFrac inp fuel i sig fe cnt).1 ∧ (genFrac inp fuel i sig fe cnt).1 ≤ i + fuel ∧
      (genFrac inp fuel i sig fe cnt).2.1 < 2 ^ 64 ∧ (genFrac inp fuel i sig fe cnt).2.2.2 ≤ 20 ∧
      fe - (((genFrac inp fuel i sig fe cnt).1 - i : Nat) : Int) ≤ (genFrac inp fuel i sig fe cnt).2.2.1 ∧
      (genFrac inp fuel i sig fe cnt).2.2.1 ≤ fe := by
  induction fuel generalizing i sig fe cnt with
  | zero => simp [genFrac]; omega
  | succ fuel ih =>
    by_cases hi : i < inp.bytes.size
    · cases hd : isDigit (byte inp i)
      · rw [ng_genFrac_succ_stop inp fuel i sig fe cnt hd]; simp; omega
      · rw [ng_genFrac_succ_digit inp fuel i sig fe cnt hi hd]
        have hdv : digitVal (byte inp i) < 10 := by
          have := ng_isDigit_toNat (byte inp i); rw [hd] at this; simp at this
          simp only [digitVal]; omega
        obtain ⟨a1, a2, a3, a4⟩ := ng_fracStep_inv sig fe cnt _ hsig hc hdv
        have := ih (i + 1) _ (ng_fracStep sig fe cnt (digitVal (byte inp i))).2.1 _ a1 a2
        omega
    · have : genFrac inp (fuel + 1) i sig fe cnt = (i, sig, fe, cnt) := by
        unfold genFrac; simp [hi]
      rw [this]; simp; omega

/-- `3:` at the end of the input: `b.hs .Lng_end_frac`. -/
theorem ng_frac_end {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (x : BitVec 64)
    (hpc : s.pc = base + 0x1f5c#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = x) (h1 : s.readReg64 .x1 = x)
    (k : ∀ t, t.pc = base + 0x1fb8#64 → NgK [] s t → SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1f5c
  have hf1 := stage2_fetch base numr_decode_0x1f60
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  exact k _ (by simp) (by ng_gk_tac)

/-- **The fraction-digit loop** `3:` from position `i`, computing `genFrac`. -/
theorem ng_frac_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (inp : Input) (base : BitVec 64) (P : SepProp) (buf : BitVec 64)
    (hnw : buf.toNat + inp.bytes.size < 2 ^ 64)
    (hload : ∀ j, j < inp.bytes.size → SepLoad8 (buf + BitVec.ofNat 64 j) P (byte inp j).toBitVec) :
    ∀ (fuel i sig : Nat) (fe : Int) (cnt : Nat) (s : State), i + fuel = inp.bytes.size →
    sig < 2 ^ 64 → cnt ≤ 20 →
    s.pc = base + 0x1f5c#64 → s.status = .Running →
    s.readReg64 .x19 = buf + BitVec.ofNat 64 i →
    s.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size →
    s.readReg64 .x21 = BitVec.ofNat 64 sig → s.readReg64 .x22 = BitVec.ofInt 64 fe →
    s.readReg64 .x23 = BitVec.ofNat 64 cnt → s.readReg64 .x14 = 10#64 →
    (∀ t, NgK [.x10, .x12, .x19, .x21, .x22, .x23] s t →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (genFrac inp fuel i sig fe cnt).1 →
      t.readReg64 .x21 = BitVec.ofNat 64 (genFrac inp fuel i sig fe cnt).2.1 →
      t.readReg64 .x22 = BitVec.ofInt 64 (genFrac inp fuel i sig fe cnt).2.2.1 →
      t.readReg64 .x23 = BitVec.ofNat 64 (genFrac inp fuel i sig fe cnt).2.2.2 →
      ((genFrac inp fuel i sig fe cnt).1 = inp.bytes.size ∧ t.pc = base + 0x1fb8#64) ∨
      ((genFrac inp fuel i sig fe cnt).1 < inp.bytes.size ∧
        isDigit (byte inp (genFrac inp fuel i sig fe cnt).1) = false ∧
        t.readReg64 .x10 = (byte inp (genFrac inp fuel i sig fe cnt).1).toBitVec.zeroExtend 64 ∧
        t.pc = base + 0x1fc8#64) →
      SepWP (stage2WordsProgram base) tpc t P post) →
    SepWP (stage2WordsProgram base) tpc s P post := by
  intro fuel
  induction fuel with
  | zero =>
    intro i sig fe cnt s hi hsig hcnt hpc hrun h19 h1 h21 h22 h23 h14 k
    have hi' : i = inp.bytes.size := by omega
    subst hi'
    refine ng_frac_end base s P _ hpc hrun h19 h1 ?_
    intro t hpct hk
    have hg : genFrac inp 0 inp.bytes.size sig fe cnt = (inp.bytes.size, sig, fe, cnt) := rfl
    rw [hg] at k
    exact k t (hk.mono (by simp)) ((hk.regs .x19 (by simp)).trans h19)
      ((hk.regs .x21 (by simp)).trans h21) ((hk.regs .x22 (by simp)).trans h22)
      ((hk.regs .x23 (by simp)).trans h23) (Or.inl ⟨rfl, hpct⟩)
  | succ fuel ih =>
    intro i sig fe cnt s hi hsig hcnt hpc hrun h19 h1 h21 h22 h23 h14 k
    have hlt : i < inp.bytes.size := by omega
    refine ng_frac_iter base s P buf inp.bytes.size i sig cnt fe (byte inp i) hpc hrun h19 h1 h21 h22
      h23 h14 hlt hnw hsig hcnt (hload i hlt) ?_ ?_
    · intro t hpct hk hd hx10
      rw [ng_genFrac_succ_stop inp fuel i sig fe cnt hd] at k
      exact k t (hk.mono (by simp)) ((hk.regs .x19 (by simp)).trans h19)
        ((hk.regs .x21 (by simp)).trans h21) ((hk.regs .x22 (by simp)).trans h22)
        ((hk.regs .x23 (by simp)).trans h23) (Or.inr ⟨hlt, hd, hx10, hpct⟩)
    · intro t hpct hk hd h19' h21' h22' h23'
      rw [ng_genFrac_succ_digit inp fuel i sig fe cnt hlt hd] at k
      have hdv : digitVal (byte inp i) < 10 := by
        have := ng_isDigit_toNat (byte inp i); rw [hd] at this; simp at this
        simp only [digitVal]; omega
      obtain ⟨a1, a2, _, _⟩ := ng_fracStep_inv sig fe cnt _ hsig hcnt hdv
      refine ih (i + 1) _ _ _ t (by omega) a1 a2 hpct hk.run h19'
        ((hk.regs .x1 (by simp)).trans h1) h21' h22' h23' ((hk.regs .x14 (by simp)).trans h14) ?_
      intro t' hk' a b c d e
      exact k t' (hk.trans hk') a b c d e

end SimdJson.Stage2
