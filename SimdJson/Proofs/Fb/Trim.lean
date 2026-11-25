import SimdJson.Proofs.Fb.Scan

/-!
# Exact fallback: the sticky digit, the trailing-zero trim (`fbTrim`) and the `sci` bounds
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte fbTrim)

set_option linter.literalFetch false

/-- All kept digits are decimal digits. -/
def FbDec (digs : List Nat) : Prop := ∀ j, j < digs.length → digs.getD j 0 < 10

theorem fbDigs_dropLast {dg : List (BitVec 8)} {digs : List Nat} (h : FbDigs dg digs) :
    FbDigs dg digs.dropLast := by
  refine ⟨h.1, fun j hj => ?_⟩
  simp only [List.length_dropLast] at hj
  rw [h.2 j (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_dropLast]
  simp [hj]

theorem fbDec_dropLast {digs : List Nat} (h : FbDec digs) : FbDec digs.dropLast := by
  intro j hj
  simp only [List.length_dropLast] at hj
  have := h j (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_dropLast] at *
  simp only [show j < digs.length - 1 from hj, if_true] at *
  exact this

theorem fb_last_zero {dg : List (BitVec 8)} {digs : List Nat} (h : FbDigs dg digs) (hd : FbDec digs)
    (hn : 0 < digs.length) :
    (BitVec.zeroExtend 64 (dg.getD (digs.length - 1) 0#8) == 0#64) =
      (digs.getLast? == some 0) := by
  rw [h.2 _ (by omega)]
  have h10 := hd (digs.length - 1) (by omega)
  have hl : digs.getLast? = some (digs.getD (digs.length - 1) 0) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  rw [hl]
  generalize digs.getD (digs.length - 1) 0 = x at *
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

/-- **The trim loop** (`0x22fc`): drops trailing zeros while more than one digit is left. -/
theorem fb_trim_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8)) (s0 : State) :
    ∀ (n : Nat) (digs : List Nat) (fe : Int) (s : State),
      digs.length ≤ n → 0 < digs.length → digs.length ≤ 769 → FbDigs dg digs → FbDec digs →
      s.pc = base + 0x22fc#64 → Keeps [.x10, .x11, .x22, .x24] s0 s →
      s.readReg64 .x21 = a + 1216#64 → s.readReg64 .x22 = BitVec.ofNat 64 digs.length →
      s.readReg64 .x24 = BitVec.ofInt 64 fe →
      (∀ t, Keeps [.x10, .x11, .x22, .x24] s0 t → t.pc = base + 0x231c#64 →
        t.readReg64 .x22 = BitVec.ofNat 64 (fbTrim n digs fe).1.length →
        t.readReg64 .x24 = BitVec.ofInt 64 (fbTrim n digs fe).2 →
        SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg) ∗ Q) post) →
      SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x22fc
  have hf1 := stage2_fetch base fb_decode_0x2300
  have hf2 := stage2_fetch base fb_decode_0x2304
  have hf3 := stage2_fetch base fb_decode_0x2308
  have hf4 := stage2_fetch base fb_decode_0x230c
  have hf5 := stage2_fetch base fb_decode_0x2310
  have hf6 := stage2_fetch base fb_decode_0x2314
  have hf7 := stage2_fetch base fb_decode_0x2318
  intro n
  induction n with
  | zero => intro digs fe s h; omega
  | succ n ih =>
    intro digs fe s hn hpos hlen hdg hdec hpc hk h21 h22 h24 k
    have hrun := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_ofNat _ 1 (by omega) (by omega)]
    by_cases h1 : digs.length ≤ 1
    · rw [if_pos (by simp; omega)]
      have hT : fbTrim (n + 1) digs fe = (digs, fe) := by
        simp only [fbTrim]; rw [if_neg (by simp; omega)]
      rw [hT] at k
      exact k _ (by keeps_tac hk) (by simp) (by regs_simp [h22]) (by regs_simp [h24])
    · rw [if_neg (by simp; omega)]
      wp_step
      rw [ofNat_sub_one (by omega)]
      refine step_ldrb_reg (by simp) (by simp [hrun]) hf3 (by regs_simp [h21]) (by regs_simp [])
        (fb_load_digit (a := a) (Q := Q) (digs.length - 1) (by rw [hdg.1]; omega)) rfl ?_
      wp_step
      rw [fb_last_zero hdg hdec (by omega)]
      by_cases hz : digs.getLast? = some 0
      · rw [if_neg (by simp [hz])]
        have hT : fbTrim (n + 1) digs fe = fbTrim n digs.dropLast (fe + 1) := by
          simp only [fbTrim]; rw [if_pos (by simp [hz]; omega)]
        rw [hT] at k
        wp_step
        wp_step
        wp_step
        refine ih digs.dropLast (fe + 1) _ (by simp; omega) (by simp; omega) (by simp; omega)
          (fbDigs_dropLast hdg) (fbDec_dropLast hdec) (by simp) (by keeps_tac hk)
          (by regs_simp [h21]) (by regs_simp []; simp) (by regs_simp [h24]; simp [fb_ofInt_succ]) k
      · rw [if_pos (by simp [hz])]
        have hT : fbTrim (n + 1) digs fe = (digs, fe) := by
          simp only [fbTrim]; rw [if_neg (by simp [hz])]
        rw [hT] at k
        exact k _ (by keeps_tac hk) (by simp) (by regs_simp [h22]) (by regs_simp [h24])

/-- The digits and exponent after the sticky digit. -/
def fbSticky (digs : List Nat) (trunc : Bool) (fe : Int) : List Nat × Int :=
  if trunc then (digs ++ [1], fe - 1) else (digs, fe)

/-- The digits and exponent after the trim. -/
def fbTrimmed (digs : List Nat) (trunc : Bool) (fe : Int) : List Nat × Int :=
  fbTrim (fbSticky digs trunc fe).1.length (fbSticky digs trunc fe).1 (fbSticky digs trunc fe).2

theorem fbTrim_len : ∀ (n : Nat) (digs : List Nat) (fe : Int),
    (fbTrim n digs fe).1.length ≤ digs.length ∧
    (0 < digs.length → 0 < (fbTrim n digs fe).1.length) ∧
    (fbTrim n digs fe).1.length + (fbTrim n digs fe).2 = digs.length + fe := by
  intro n
  induction n with
  | zero => intro digs fe; simp [fbTrim]
  | succ n ih =>
    intro digs fe
    simp only [fbTrim]
    split
    · rename_i h
      have := ih digs.dropLast (fe + 1)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_dropLast] at this
      refine ⟨by omega, fun _ => by omega, by omega⟩
    · exact ⟨Nat.le_refl _, id, rfl⟩

theorem fbTrim_dec : ∀ (n : Nat) (digs : List Nat) (fe : Int), FbDec digs →
    FbDec (fbTrim n digs fe).1 := by
  intro n
  induction n with
  | zero => intro digs fe h; exact h
  | succ n ih =>
    intro digs fe h
    simp only [fbTrim]
    split
    · exact ih _ _ (fbDec_dropLast h)
    · exact h

theorem fbTrim_digs (dg : List (BitVec 8)) : ∀ (n : Nat) (digs : List Nat) (fe : Int),
    FbDigs dg digs → FbDigs dg (fbTrim n digs fe).1 := by
  intro n
  induction n with
  | zero => intro digs fe h; exact h
  | succ n ih =>
    intro digs fe h
    simp only [fbTrim]
    split
    · exact ih _ _ (fbDigs_dropLast h)
    · exact h

theorem fb_toInt_ofInt (x : Int) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem fb_cmn325 (x : BitVec 64) :
    ConditionHolds .LT (addsPState64 x 325#64) = x.slt (-325#64) := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]; bv_decide

theorem fb_slt_309 (x : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    (309#64).slt (BitVec.ofInt 64 x) = decide (309 < x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, fb_toInt_ofInt x (by omega) (by omega)]
  exact Iff.rfl

theorem fb_slt_m325 (x : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    (BitVec.ofInt 64 x).slt (-325#64) = decide (x < -325) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, fb_toInt_ofInt x (by omega) (by omega)]
  exact Iff.rfl

/-- **`.Lfb_parsed`** (`0x22e4`) to `0x2334`: zero mantissa, sticky digit, trim, `sci` bounds. -/
theorem fb_post_scan {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8)) (s : State)
    (digs : List Nat) (trunc : Bool) (fe : Int)
    (hpc : s.pc = base + 0x22e4#64) (hrun : s.status = .Running)
    (h21 : s.readReg64 .x21 = a + 1216#64) (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = (if trunc then 1#64 else 0#64))
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hdec : FbDec digs) (hlen : digs.length ≤ 768)
    (hfe1 : -2 ^ 61 < fe) (hfe2 : fe < 2 ^ 61)
    (kz : digs = [] → ∀ t, t.pc = base + 0x259c#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg) ∗ Q) post)
    (kfail : digs ≠ [] →
      309 < (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 →
      ∀ t dg', t.pc = base + 0x25a8#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post)
    (kz2 : digs ≠ [] →
      (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 < -325 →
      ∀ t dg', t.pc = base + 0x259c#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post)
    (kgo : digs ≠ [] →
      -325 ≤ (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 →
      (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 ≤ 309 →
      ∀ t dg', t.pc = base + 0x2334#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      t.readReg64 .x21 = a + 1216#64 →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbTrimmed digs trunc fe).1.length →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbTrimmed digs trunc fe).2 →
      FbDigs dg' (fbTrimmed digs trunc fe).1 → FbDec (fbTrimmed digs trunc fe).1 →
      0 < (fbTrimmed digs trunc fe).1.length → (fbTrimmed digs trunc fe).1.length ≤ 769 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x22e4
  have hf1 := stage2_fetch base fb_decode_0x22e8
  have hf2 := stage2_fetch base fb_decode_0x22ec
  have hf3 := stage2_fetch base fb_decode_0x22f0
  have hf4 := stage2_fetch base fb_decode_0x22f4
  have hf5 := stage2_fetch base fb_decode_0x22f8
  have hk0 := Keeps.refl [.x10, .x11, .x22, .x24] s hrun
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  rw [fb_beq0 _ (by omega)]
  by_cases h0 : digs = []
  · rw [if_pos (by simp [h0])]
    exact kz h0 _ (by simp) (by keeps_tac hk0)
  rw [if_neg (by simp [h0])]
  have hpos : 0 < digs.length := List.length_pos_iff.mpr h0
  -- the trim, then the bounds, from the sticky result
  have tail : ∀ (t : State) (dg1 : List (BitVec 8)), t.pc = base + 0x22fc#64 →
      Keeps [.x10, .x11, .x22, .x24] s t → t.readReg64 .x21 = a + 1216#64 →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbSticky digs trunc fe).1.length →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbSticky digs trunc fe).2 →
      FbDigs dg1 (fbSticky digs trunc fe).1 → FbDec (fbSticky digs trunc fe).1 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg1) ∗ Q) post := by
    intro t dg1 hpct hkt ht21 ht22 ht24 hdg1 hdec1
    have hl1 : 0 < (fbSticky digs trunc fe).1.length ∧ (fbSticky digs trunc fe).1.length ≤ 769 ∧
        -2 ^ 61 - 1 < (fbSticky digs trunc fe).2 ∧ (fbSticky digs trunc fe).2 ≤ fe := by
      unfold fbSticky; split <;> simp <;> omega
    refine fb_trim_loop base a Q dg1 s _ _ _ t (Nat.le_refl _) hl1.1 hl1.2.1 hdg1 hdec1 hpct hkt
      ht21 ht22 ht24 ?_
    intro u hku hpcu hu22 hu24
    have hT := fbTrim_len (fbSticky digs trunc fe).1.length (fbSticky digs trunc fe).1
      (fbSticky digs trunc fe).2
    have hTd := fbTrim_dec (fbSticky digs trunc fe).1.length (fbSticky digs trunc fe).1
      (fbSticky digs trunc fe).2 hdec1
    rw [← fbTrimmed] at hu22 hu24 hT hTd
    have hf6 := stage2_fetch base fb_decode_0x231c
    have hf7 := stage2_fetch base fb_decode_0x2320
    have hf8 := stage2_fetch base fb_decode_0x2324
    have hf9 := stage2_fetch base fb_decode_0x2328
    have hf10 := stage2_fetch base fb_decode_0x232c
    have hf11 := stage2_fetch base fb_decode_0x2330
    have hrunu := hku.1
    generalize hsci : (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 = sci
      at kfail kz2 kgo
    have hx : BitVec.ofInt 64 (fbTrimmed digs trunc fe).2 +
        BitVec.ofNat 64 (fbTrimmed digs trunc fe).1.length - 1#64 = BitVec.ofInt 64 sci := by
      rw [← hsci, ← fb_ofInt_pred, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    have hsb1 : -2 ^ 61 - 2 < sci := by omega
    have hsb2 : sci < 2 ^ 61 + 800 := by omega
    wp_step
    wp_step
    wp_step
    wp_step
    have hkut : Keeps [.x10, .x11, .x22, .x24] s u := hku
    rw [fb_slt_309 sci (by omega) (by omega)]
    by_cases hg : 309 < sci
    · rw [if_pos (by simp [hg])]
      exact kfail h0 hg _ _ (by simp) (by keeps_tac hkut)
    rw [if_neg (by simp [hg])]
    wp_step
    wp_step
    rw [fb_cmn325, fb_slt_m325 sci (by omega) (by omega)]
    by_cases hl : sci < -325
    · rw [if_pos (by simp [hl])]
      exact kz2 h0 hl _ _ (by simp) (by keeps_tac hkut)
    rw [if_neg (by simp [hl])]
    exact kgo h0 (by omega) (by omega) _ _ (by simp) (by keeps_tac hkut)
      (by regs_simp []; rw [(hku.2.2.1 .x21 (by simp)), h21]) (by regs_simp [hu22])
      (by regs_simp [hu24]) (fbTrim_digs dg1 _ _ _ hdg1) hTd (hT.2.1 hl1.1) (by omega)
  wp_step
  cases trunc with
  | false =>
    rw [if_pos (by simp)]
    exact tail _ dg (by simp) (by keeps_tac hk0) (by regs_simp [h21]) (by regs_simp [h22]; rfl)
      (by regs_simp [h24]; rfl) hdg hdec
  | true =>
    rw [if_neg (by simp)]
    wp_step
    refine fb_step_strb_reg (by simp) (by simp [hrun]) hf3 (by regs_simp [h21]) (by regs_simp [h22])
      (v := BitVec.ofNat 8 1) (by simp [State.readReg32])
      (fb_store_digit (a := a) (Q := Q) digs.length (BitVec.ofNat 8 1) (by rw [hdg.1]; omega))
      rfl ?_
    intro m
    wp_step
    wp_step
    refine tail _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h21])
      (by regs_simp [h22]; simp [fbSticky, fb_ofNat_succ]) (by regs_simp [h24]; simp [fbSticky, fb_ofInt_pred])
      (by simpa [fbSticky] using fbDigs_push hdg 1 (by omega)) ?_
    intro j hj
    simp only [fbSticky, if_true, List.length_append, List.length_singleton] at hj ⊢
    rw [List.getD_eq_getElem?_getD]
    by_cases hjl : j < digs.length
    · rw [List.getElem?_append_left hjl]
      have := hdec j hjl; rw [List.getD_eq_getElem?_getD] at this; exact this
    · rw [List.getElem?_append_right (by omega)]
      have : j - digs.length = 0 := by omega
      simp [this]

end SimdJson.Stage2
