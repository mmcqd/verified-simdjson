import SimdJson.Proofs.Fb.Steps

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte fbInt)

set_option linter.literalFetch false

theorem fb_ule_addr (bf : BitVec 64) (n m : Nat) (hn : bf.toNat + n < 2 ^ 64)
    (hm : bf.toNat + m < 2 ^ 64) :
    (bf + BitVec.ofNat 64 n).ule (bf + BitVec.ofNat 64 m) = decide (n ≤ m) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := m) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp

theorem fb_digit_ult (b : UInt8) :
    (9#32).ult (BitVec.zeroExtend 32 b.toBitVec - 48#32) = !isDigit b := by
  have hb := b.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, isDigit, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  simp only [UInt8.le_iff_toNat_le, decide_eq_false_iff_not, Nat.not_le]
  have h1 : (0x30 : UInt8).toNat = 48 := rfl
  have h2 : (0x39 : UInt8).toNat = 57 := rfl
  rw [h1, h2]
  omega

theorem fb_digit_val (b : UInt8) (h : isDigit b = true) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec - 48#32) =
      BitVec.ofNat 64 (SimdJson.Model.Stage2.digitVal b) := by
  have hb := b.toNat_lt
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    SimdJson.Model.Stage2.digitVal]
  have h1 : (0x30 : UInt8).toNat = 48 := rfl
  have h2 : (0x39 : UInt8).toNat = 57 := rfl
  rw [h1, h2] at h
  omega

theorem fb_digitVal_lt (b : UInt8) (h : isDigit b = true) : SimdJson.Model.Stage2.digitVal b < 10 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h2 : (0x39 : UInt8).toNat = 57 := rfl
  simp only [SimdJson.Model.Stage2.digitVal]; omega

/-- One integer digit `d` of the fallback's scan (the body of `fbInt`). -/
def fbIntStep (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) : List Nat × Bool × Int :=
  if digs.isEmpty && d == 0 then (digs, trunc, fe)
  else if digs.length < 768 then (digs ++ [d], trunc, fe)
  else (digs, trunc || d != 0, fe + 1)

theorem fb_ofNat_lt768 (n : Nat) (hn : n ≤ 768) :
    (BitVec.ofNat 64 n).ult 768#64 = decide (n < 768) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem fb_ule_ofNat (c n : Nat) (hc : c < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 c).ule (BitVec.ofNat 64 n) = decide (c ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn]

theorem fb_ofNat_succ (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem fb_ofInt_succ (x : Int) : BitVec.ofInt 64 x + 1#64 = BitVec.ofInt 64 (x + 1) := by
  rw [BitVec.ofInt_add]; rfl

theorem fb_ofInt_pred (x : Int) : BitVec.ofInt 64 x - 1#64 = BitVec.ofInt 64 (x - 1) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.sub_eq_add_neg]; rfl

theorem fb_ext_trunc (d : Nat) (hd : d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem fb_beq0 (d : Nat) (hd : d < 2 ^ 32) : (BitVec.ofNat 64 d == 0#64) = decide (d = 0) := by
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

theorem fb_trunc_bv (b : Bool) : (if b then 1#64 else 0#64) = (if b then 1#64 else 0#64) := rfl

/-- `0x21e4`: a digit that is kept or counted. -/
theorem fb_int_tail {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8))
    (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) (hd : d < 10)
    (hne : (digs.isEmpty && d == 0) = false)
    (hpc : s.pc = base + 0x21e4#64) (hrun : s.status = .Running)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 d) (h21 : s.readReg64 .x21 = a + 1216#64)
    (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = if trunc then 1#64 else 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hlen : digs.length ≤ 768)
    (k : ∀ (t : State) (dg' : List (BitVec 8)), t.pc = base + 0x2204#64 →
      Keeps [.x22, .x23, .x24] s t →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbIntStep digs trunc fe d).1.length →
      t.readReg64 .x23 = (if (fbIntStep digs trunc fe d).2.1 then 1#64 else 0#64) →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbIntStep digs trunc fe d).2.2 →
      FbDigs dg' (fbIntStep digs trunc fe d).1 → (fbIntStep digs trunc fe d).1.length ≤ 768 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf2 := stage2_fetch base fb_decode_0x21e4
  have hf3 := stage2_fetch base fb_decode_0x21e8
  have hf4 := stage2_fetch base fb_decode_0x21ec
  have hf5 := stage2_fetch base fb_decode_0x21f0
  have hf6 := stage2_fetch base fb_decode_0x21f4
  have hf7 := stage2_fetch base fb_decode_0x21f8
  have hf8 := stage2_fetch base fb_decode_0x21fc
  have hf9 := stage2_fetch base fb_decode_0x2200
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  by_cases hlt : digs.length < 768
  · have hst : fbIntStep digs trunc fe d = (digs ++ [d], trunc, fe) := by
      simp [fbIntStep, hne, hlt]
    have hk0 := Keeps.refl [.x22, .x23, .x24] s hrun
    rw [fb_ule_ofNat 768 _ (by omega) (by omega), if_neg (by simp; omega)]
    refine fb_step_strb_reg (by simp) (by simp [hrun]) hf4 (by regs_simp [h21]) (by regs_simp [h22])
      ?_ (fb_store_digit (a := a) (Q := Q) digs.length (BitVec.ofNat 8 d) (by rw [hdg.1]; omega))
      rfl ?_
    · simp [State.readReg32, h11]
    intro m
    wp_step
    wp_step
    rw [hst] at k
    refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22]; simp [fb_ofNat_succ])
      (by regs_simp [h23]) (by regs_simp [h24]) (fbDigs_push hdg d (by omega)) (by simp; omega)
  · have hst : fbIntStep digs trunc fe d = (digs, trunc || d != 0, fe + 1) := by
      simp [fbIntStep, hne, hlt]
    have hk0 := Keeps.refl [.x22, .x23, .x24] s hrun
    rw [fb_ule_ofNat 768 _ (by omega) (by omega), if_pos (by simp; omega)]
    rw [hst] at k
    wp_step
    wp_step
    rw [fb_ext_trunc d (by omega), fb_beq0 d (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22])
        (by regs_simp [h23]; simp [hd0]) (by regs_simp [h24]; simp [fb_ofInt_succ]) hdg hlen
    · rw [if_neg (by simp [hd0])]
      wp_step
      refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22])
        (by regs_simp []; simp [hd0]) (by regs_simp [h24]; simp [fb_ofInt_succ]) hdg hlen

/-- `0x21dc`: what one integer digit does to the kept digits, `x22`, `x23`, `x24`. -/
theorem fb_int_digit {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8))
    (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) (hd : d < 10)
    (hpc : s.pc = base + 0x21dc#64) (hrun : s.status = .Running)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 d) (h21 : s.readReg64 .x21 = a + 1216#64)
    (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = if trunc then 1#64 else 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hlen : digs.length ≤ 768)
    (k : ∀ (t : State) (dg' : List (BitVec 8)), t.pc = base + 0x2204#64 →
      Keeps [.x22, .x23, .x24] s t →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbIntStep digs trunc fe d).1.length →
      t.readReg64 .x23 = (if (fbIntStep digs trunc fe d).2.1 then 1#64 else 0#64) →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbIntStep digs trunc fe d).2.2 →
      FbDigs dg' (fbIntStep digs trunc fe d).1 → (fbIntStep digs trunc fe d).1.length ≤ 768 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x21dc
  have hf1 := stage2_fetch base fb_decode_0x21e0
  have hf2 := stage2_fetch base fb_decode_0x21e4
  have hf3 := stage2_fetch base fb_decode_0x21e8
  have hf4 := stage2_fetch base fb_decode_0x21ec
  have hf5 := stage2_fetch base fb_decode_0x21f0
  have hf6 := stage2_fetch base fb_decode_0x21f4
  have hf7 := stage2_fetch base fb_decode_0x21f8
  have hf8 := stage2_fetch base fb_decode_0x21fc
  have hf9 := stage2_fetch base fb_decode_0x2200
  show SepWP (stage2WordsProgram base) _ _ _ _
  have hk0 := Keeps.refl [.x22, .x23, .x24] s hrun
  wp_step
  rw [fb_beq0 _ (by omega)]
  by_cases hl0 : digs.length = 0
  · rw [if_neg (by simp [hl0])]
    have he : digs.isEmpty = true := by simp [List.isEmpty_iff, List.length_eq_zero_iff.mp hl0]
    wp_step
    rw [fb_ext_trunc d (by omega), fb_beq0 d (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      have hst : fbIntStep digs trunc fe d = (digs, trunc, fe) := by simp [fbIntStep, he, hd0]
      rw [hst] at k
      exact k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22]) (by regs_simp [h23])
        (by regs_simp [h24]) hdg hlen
    · rw [if_neg (by simp [hd0])]
      exact fb_int_tail base _ a Q dg digs trunc fe d hd (by simp [hd0]) (by simp) (by simp [hrun])
        (by regs_simp [h11]) (by regs_simp [h21]) (by regs_simp [h22]) (by regs_simp [h23])
        (by regs_simp [h24]) hdg hlen
        (fun t dg' h1 h2 => k t dg' h1 (Keeps.trans (by keeps_tac hk0) h2))
  · rw [if_pos (by simp [hl0])]
    have he : digs.isEmpty = false := by
      cases digs with
      | nil => simp at hl0
      | cons _ _ => rfl
    exact fb_int_tail base _ a Q dg digs trunc fe d hd (by simp [he]) (by simp) (by simp [hrun])
      (by regs_simp [h11]) (by regs_simp [h21]) (by regs_simp [h22]) (by regs_simp [h23])
      (by regs_simp [h24]) hdg hlen
      (fun t dg' h1 h2 => k t dg' h1 (Keeps.trans (by keeps_tac hk0) h2))

/-- The registers the scan writes. -/
abbrev fbScanWs : List Reg := [.x10, .x11, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

theorem fbInt_digit (inp : Input) (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int)
    (hi : i < inp.bytes.size) (hd : isDigit (byte inp i) = true) :
    fbInt inp (n + 1) i digs trunc fe =
      fbInt inp n (i + 1) (fbIntStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).1
        (fbIntStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).2.1
        (fbIntStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).2.2 := by
  rw [fbInt]
  simp only [hi, hd, decide_true, Bool.and_self, if_true, fbIntStep]
  split <;> (try split) <;> rfl

theorem fbInt_nondigit (inp : Input) (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int)
    (hd : isDigit (byte inp i) = false) :
    fbInt inp (n + 1) i digs trunc fe = (i, digs, trunc, fe) := by
  rw [fbInt]; simp [hd]

/-- Where the integer-digit loop leaves the machine, for the model's result `r`. -/
def FbIntOut (base a bf : BitVec 64) (inp : Input) (s0 t : State)
    (r : Nat × List Nat × Bool × Int) (dg' : List (BitVec 8)) : Prop :=
  Keeps fbScanWs s0 t ∧ t.readReg64 .x19 = bf + BitVec.ofNat 64 r.1 ∧
  t.readReg64 .x21 = a + 1216#64 ∧ t.readReg64 .x22 = BitVec.ofNat 64 r.2.1.length ∧
  t.readReg64 .x23 = (if r.2.2.1 then 1#64 else 0#64) ∧
  t.readReg64 .x24 = BitVec.ofInt 64 r.2.2.2 ∧ FbDigs dg' r.2.1 ∧ r.2.1.length ≤ 768 ∧
  r.1 ≤ inp.bytes.size ∧
  ((inp.bytes.size = r.1 ∧ t.pc = base + 0x22e4#64) ∨
   (r.1 < inp.bytes.size ∧ isDigit (byte inp r.1) = false ∧ t.pc = base + 0x220c#64 ∧
     t.readReg64 .x10 = BitVec.zeroExtend 64 (byte inp r.1).toBitVec))

/-- **The integer-digit loop** (`0x21c4`), by induction on the bytes left. -/
theorem fb_int_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a bf : BitVec 64) (inp : Input) (Q : SepProp) (s0 : State)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64)
    (h1 : s0.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q (byte inp i).toBitVec) :
    ∀ (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) (dg : List (BitVec 8)) (s : State),
      i + n = inp.bytes.size → s.pc = base + 0x21c4#64 → Keeps fbScanWs s0 s →
      s.readReg64 .x19 = bf + BitVec.ofNat 64 i → s.readReg64 .x21 = a + 1216#64 →
      s.readReg64 .x22 = BitVec.ofNat 64 digs.length →
      s.readReg64 .x23 = (if trunc then 1#64 else 0#64) → s.readReg64 .x24 = BitVec.ofInt 64 fe →
      FbDigs dg digs → digs.length ≤ 768 →
      (∀ t dg', FbIntOut base a bf inp s0 t (fbInt inp n i digs trunc fe) dg' →
        SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) →
      SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x21c4
  have hf1 := stage2_fetch base fb_decode_0x21c8
  have hf2 := stage2_fetch base fb_decode_0x21cc
  have hf3 := stage2_fetch base fb_decode_0x21d0
  have hf4 := stage2_fetch base fb_decode_0x21d4
  have hf5 := stage2_fetch base fb_decode_0x21d8
  have hf6 := stage2_fetch base fb_decode_0x2204
  have hf7 := stage2_fetch base fb_decode_0x2208
  intro n
  induction n with
  | zero =>
    intro i digs trunc fe dg s hn hpc hk h19 h21 h22 h23 h24 hdg hlen k
    have h1s : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size :=
      (hk.2.2.1 .x1 (by simp [fbScanWs])).trans h1
    have hrun := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_addr bf _ _ (by omega) (by omega), if_pos (by simp; omega)]
    rw [show fbInt inp 0 i digs trunc fe = (i, digs, trunc, fe) from rfl] at k
    refine k _ _ ⟨by keeps_tac hk, by regs_simp [h19], by regs_simp [h21], by regs_simp [h22],
      by regs_simp [h23], by regs_simp [h24], hdg, hlen, by simp [fbInt]; omega,
      Or.inl ⟨by simp [fbInt]; omega, by simp⟩⟩
  | succ n ih =>
    intro i digs trunc fe dg s hn hpc hk h19 h21 h22 h23 h24 hdg hlen k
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
      refine fb_int_digit base _ a Q dg digs trunc fe _ hd (by simp) (by simp [hrun])
        (by regs_simp []; exact fb_digit_val _ hdig) (by regs_simp [h21]) (by regs_simp [h22])
        (by regs_simp [h23]) (by regs_simp [h24]) hdg hlen ?_
      intro t dg' hpct hkt ht22 ht23 ht24 hdg' hlen'
      have hrt := hkt.1
      wp_step
      wp_step
      refine ih (i + 1) _ _ _ dg' _ (by omega) (by simp) ?_ ?_ ?_ ht22 ht23 ht24 hdg' hlen' ?_
      · refine Keeps.setPC (Keeps.write ?_ (by simp) (by simp))
        refine Keeps.trans ?_ (Keeps.mono hkt (by simp))
        keeps_tac hk
      · have e := hkt.2.2.1 .x19 (by simp)
        regs_simp []
        rw [e]; regs_simp [h19]; rw [BitVec.add_assoc, fb_ofNat_succ]
      · have e := hkt.2.2.1 .x21 (by simp)
        regs_simp []
        rw [e]; regs_simp [h21]
      · rw [fbInt_digit inp n i digs trunc fe (by omega) hdig] at k
        exact k
    · have hnd : isDigit (byte inp i) = false := by simpa using hdig
      rw [if_pos (by simp [hnd])]
      rw [fbInt_nondigit inp n i digs trunc fe hnd] at k
      refine k _ _ ⟨by keeps_tac hk, by regs_simp [h19], by regs_simp [h21], by regs_simp [h22],
        by regs_simp [h23], by regs_simp [h24], hdg, hlen, by simp; omega,
        Or.inr ⟨by simp; omega, hnd, by simp, by regs_simp []⟩⟩

end SimdJson.Stage2
