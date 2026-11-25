import SimdJson.Proofs.Fb.FracLoop

/-!
# Exact fallback: the exponent digits (`expDigits`, `0x22a8`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte expDigits digitVal)

set_option linter.literalFetch false

theorem expDigits_digit (inp : Input) (n i acc : Nat)
    (hi : i < inp.bytes.size) (hd : isDigit (byte inp i) = true) :
    expDigits inp (n + 1) i acc =
      expDigits inp n (i + 1) (if acc < 10 ^ 15 then acc * 10 + digitVal (byte inp i) else acc) := by
  rw [expDigits]; simp [hi, hd]

theorem expDigits_nondigit (inp : Input) (n i acc : Nat) (hd : isDigit (byte inp i) = false) :
    expDigits inp (n + 1) i acc = (i, acc) := by
  rw [expDigits]; simp [hd]

theorem expDigits_lt (inp : Input) : ∀ (n i acc : Nat), acc < 10 ^ 16 →
    (expDigits inp n i acc).2 < 10 ^ 16 := by
  intro n
  induction n with
  | zero => intro i acc h; exact h
  | succ n ih =>
    intro i acc h
    rw [expDigits]
    split
    · apply ih
      split
      · rename_i h1 h2
        have : digitVal (byte inp i) < 10 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact fb_digitVal_lt _ h1.2
        omega
      · exact h
    · exact h

theorem expDigits_le (inp : Input) : ∀ (n i acc : Nat), i + n = inp.bytes.size →
    i ≤ (expDigits inp n i acc).1 ∧ (expDigits inp n i acc).1 ≤ inp.bytes.size := by
  intro n
  induction n with
  | zero => intro i acc h; simp [expDigits]; omega
  | succ n ih =>
    intro i acc h
    rw [expDigits]
    split
    · have := ih (i + 1) (if acc < 10 ^ 15 then acc * 10 + digitVal (byte inp i) else acc) (by omega)
      omega
    · simp; omega

theorem fb_mul10_bv (x y : BitVec 64) : y + (x + x <<< 2) <<< 1 = x * 10#64 + y := by
  bv_decide

theorem fb_mul10 (acc d : Nat) (h : acc * 10 + d < 2 ^ 64) :
    BitVec.ofNat 64 d + (BitVec.ofNat 64 acc + BitVec.ofNat 64 acc <<< 2) <<< 1 =
      BitVec.ofNat 64 (acc * 10 + d) := by
  rw [fb_mul10_bv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := acc) (by omega), Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt (a := 10) (by omega), Nat.mod_eq_of_lt (a := acc * 10) (by omega),
    Nat.mod_eq_of_lt (a := acc * 10 + d) h]

/-- **The exponent-digit loop** (`0x22a8`): `x26` accumulates `expDigits`, clamped at `x27 = L`
    (`L = 10^15`, kept opaque). Leaves at `0x22d8`. -/
theorem fb_exp_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base bf : BitVec 64) (inp : Input) (P Q : SepProp) (s0 : State) (L : Nat) (hL1 : L ≤ 10 ^ 15) (hL2 : ∀ x, x < L ↔ x < 10 ^ 15)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64)
    (h1 : s0.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q (byte inp i).toBitVec) :
    ∀ (n i acc : Nat) (s : State),
      i + n = inp.bytes.size → acc < 10 ^ 16 → s.pc = base + 0x22a8#64 → Keeps fbScanWs s0 s →
      s.readReg64 .x19 = bf + BitVec.ofNat 64 i → s.readReg64 .x26 = BitVec.ofNat 64 acc →
      s.readReg64 .x27 = BitVec.ofNat 64 L →
      (∀ t, Keeps fbScanWs s0 t → t.pc = base + 0x22d8#64 →
        t.readReg64 .x19 = bf + BitVec.ofNat 64 (expDigits inp n i acc).1 →
        t.readReg64 .x26 = BitVec.ofNat 64 (expDigits inp n i acc).2 →
        (∀ r : Reg, r ∉ [Reg.x10, .x11, .x19, .x26] → t.readReg64 r = s.readReg64 r) →
        SepWP (stage2WordsProgram base) tpc t (P ∗ Q) post) →
      SepWP (stage2WordsProgram base) tpc s (P ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x22a8
  have hf1 := stage2_fetch base fb_decode_0x22ac
  have hf2 := stage2_fetch base fb_decode_0x22b0
  have hf3 := stage2_fetch base fb_decode_0x22b4
  have hf4 := stage2_fetch base fb_decode_0x22b8
  have hf5 := stage2_fetch base fb_decode_0x22bc
  have hf6 := stage2_fetch base fb_decode_0x22c0
  have hf7 := stage2_fetch base fb_decode_0x22c4
  have hf8 := stage2_fetch base fb_decode_0x22c8
  have hf9 := stage2_fetch base fb_decode_0x22cc
  have hf10 := stage2_fetch base fb_decode_0x22d0
  have hf11 := stage2_fetch base fb_decode_0x22d4
  intro n
  induction n with
  | zero =>
    intro i acc s hn hacc hpc hk h19 h26 h27 k
    have h1s : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size :=
      (hk.2.2.1 .x1 (by simp [fbScanWs])).trans h1
    have hrun := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_addr bf _ _ (by omega) (by omega), if_pos (by simp; omega)]
    refine k _ (by keeps_tac hk) (by simp) (by regs_simp [h19]; rfl) (by regs_simp [h26]; rfl) ?_
    intro r hr; regs_simp []
  | succ n ih =>
    intro i acc s hn hacc hpc hk h19 h26 h27 k
    have h1s : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size :=
      (hk.2.2.1 .x1 (by simp [fbScanWs])).trans h1
    have hrun := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_addr bf _ _ (by omega) (by omega), if_neg (by simp; omega)]
    refine fb_step_ldrb0 (by simp) (by simp [hrun]) hf2 (by regs_simp [h19])
      (SepLoad8.right (hld i (by omega))) rfl ?_
    wp_step
    wp_step
    wp_step
    rw [fb_digit_ult]
    by_cases hdig : isDigit (byte inp i) = true
    · rw [if_neg (by simp [hdig])]
      have hd := fb_digitVal_lt _ hdig
      wp_step
      wp_step
      rw [fb_ule_ofNat L acc (by omega) (by omega)]
      rw [expDigits_digit inp n i acc (by omega) hdig] at k
      by_cases hc : acc < 10 ^ 15
      · rw [if_neg (by simp; exact (hL2 acc).2 hc)]
        wp_step
        wp_step
        wp_step
        wp_step
        rw [if_pos hc] at k
        rw [fb_digit_val _ hdig, fb_mul10 acc _ (by omega)]
        refine ih (i + 1) (acc * 10 + digitVal (byte inp i)) _ (by omega) (by omega) (by simp) (by keeps_tac hk) ?_ (by regs_simp [])
          (by regs_simp [h27]) ?_
        · regs_simp [h19]; rw [BitVec.add_assoc, fb_ofNat_succ]
        · intro t hkt hpct ht19 ht26 hregs
          refine k t hkt hpct ht19 ht26 ?_
          intro r hr
          rw [hregs r hr]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          regs_simp []
          simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      · rw [if_pos (by simp; exact Nat.le_of_not_lt (fun h => hc ((hL2 acc).1 h)))]
        rw [if_neg hc] at k
        wp_step
        wp_step
        refine ih (i + 1) acc _ (by omega) hacc (by simp) (by keeps_tac hk) ?_ (by regs_simp [h26])
          (by regs_simp [h27]) ?_
        · regs_simp [h19]; rw [BitVec.add_assoc, fb_ofNat_succ]
        · intro t hkt hpct ht19 ht26 hregs
          refine k t hkt hpct ht19 ht26 ?_
          intro r hr
          rw [hregs r hr]
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          regs_simp []
          simp [hr.1, hr.2.1, hr.2.2.1]
    · have hnd : isDigit (byte inp i) = false := by simpa using hdig
      rw [if_pos (by simp [hnd])]
      rw [expDigits_nondigit inp n i acc hnd] at k
      refine k _ (by keeps_tac hk) (by simp) (by regs_simp [h19]) (by regs_simp [h26]) ?_
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      regs_simp []
      simp [hr.1, hr.2.1]

end SimdJson.Stage2
