import SimdJson.Proofs.Fb.IntLoop

/-!
# Exact fallback: the fraction-digit loop (`fbFrac`, `0x2218`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte fbFrac)

set_option linter.literalFetch false

/-- One fraction digit `d` (the body of `fbFrac`). -/
def fbFracStep (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) : List Nat × Bool × Int :=
  if digs.isEmpty then (if d == 0 then [] else [d], trunc, fe - 1)
  else if digs.length < 768 then (digs ++ [d], trunc, fe - 1)
  else (digs, trunc || d != 0, fe)

/-- `0x2248`: a fraction digit after the first significant one. -/
theorem fb_frac_tail {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8))
    (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) (hd : d < 10)
    (hne : digs.isEmpty = false)
    (hpc : s.pc = base + 0x2248#64) (hrun : s.status = .Running)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 d) (h21 : s.readReg64 .x21 = a + 1216#64)
    (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = if trunc then 1#64 else 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hlen : digs.length ≤ 768)
    (k : ∀ (t : State) (dg' : List (BitVec 8)), t.pc = base + 0x2268#64 →
      Keeps [.x22, .x23, .x24] s t →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbFracStep digs trunc fe d).1.length →
      t.readReg64 .x23 = (if (fbFracStep digs trunc fe d).2.1 then 1#64 else 0#64) →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbFracStep digs trunc fe d).2.2 →
      FbDigs dg' (fbFracStep digs trunc fe d).1 → (fbFracStep digs trunc fe d).1.length ≤ 768 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2248
  have hf1 := stage2_fetch base fb_decode_0x224c
  have hf2 := stage2_fetch base fb_decode_0x2250
  have hf3 := stage2_fetch base fb_decode_0x2254
  have hf4 := stage2_fetch base fb_decode_0x2258
  have hf5 := stage2_fetch base fb_decode_0x225c
  have hf6 := stage2_fetch base fb_decode_0x2260
  have hf7 := stage2_fetch base fb_decode_0x2264
  generalize stage2WordsProgram base = prog at *
  have hk0 := Keeps.refl [.x22, .x23, .x24] s hrun
  wp_step
  wp_step
  by_cases hlt : digs.length < 768
  · have hst : fbFracStep digs trunc fe d = (digs ++ [d], trunc, fe - 1) := by
      simp [fbFracStep, hne, hlt]
    rw [fb_ule_ofNat 768 _ (by omega) (by omega), if_neg (by simp; omega)]
    refine fb_step_strb_reg (by simp) (by simp [hrun]) hf2 (by regs_simp [h21]) (by regs_simp [h22])
      ?_ (fb_store_digit (a := a) (Q := Q) digs.length (BitVec.ofNat 8 d) (by rw [hdg.1]; omega))
      rfl ?_
    · simp [State.readReg32, h11]
    intro m
    wp_step
    wp_step
    wp_step
    rw [hst] at k
    refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22]; simp [fb_ofNat_succ])
      (by regs_simp [h23]) (by regs_simp [h24]; simp [fb_ofInt_pred])
      (fbDigs_push hdg d (by omega)) (by simp; omega)
  · have hst : fbFracStep digs trunc fe d = (digs, trunc || d != 0, fe) := by
      simp [fbFracStep, hne, hlt]
    rw [fb_ule_ofNat 768 _ (by omega) (by omega), if_pos (by simp; omega)]
    rw [hst] at k
    wp_step
    rw [fb_ext_trunc d (by omega), fb_beq0 d (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22])
        (by regs_simp [h23]; simp [hd0]) (by regs_simp [h24]) hdg hlen
    · rw [if_neg (by simp [hd0])]
      wp_step
      refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22])
        (by regs_simp []; simp [hd0]) (by regs_simp [h24]) hdg hlen

/-- `0x2230`: one fraction digit. -/
theorem fb_frac_digit {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8))
    (digs : List Nat) (trunc : Bool) (fe : Int) (d : Nat) (hd : d < 10)
    (hpc : s.pc = base + 0x2230#64) (hrun : s.status = .Running)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 d) (h21 : s.readReg64 .x21 = a + 1216#64)
    (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = if trunc then 1#64 else 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hlen : digs.length ≤ 768)
    (k : ∀ (t : State) (dg' : List (BitVec 8)), t.pc = base + 0x2268#64 →
      Keeps [.x22, .x23, .x24] s t →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbFracStep digs trunc fe d).1.length →
      t.readReg64 .x23 = (if (fbFracStep digs trunc fe d).2.1 then 1#64 else 0#64) →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbFracStep digs trunc fe d).2.2 →
      FbDigs dg' (fbFracStep digs trunc fe d).1 → (fbFracStep digs trunc fe d).1.length ≤ 768 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2230
  have hf1 := stage2_fetch base fb_decode_0x2234
  have hf2 := stage2_fetch base fb_decode_0x2238
  have hf3 := stage2_fetch base fb_decode_0x223c
  have hf4 := stage2_fetch base fb_decode_0x2240
  have hf5 := stage2_fetch base fb_decode_0x2244
  show SepWP (stage2WordsProgram base) _ _ _ _
  have hk0 := Keeps.refl [.x22, .x23, .x24] s hrun
  wp_step
  rw [fb_beq0 _ (by omega)]
  by_cases hl0 : digs.length = 0
  · rw [if_neg (by simp [hl0])]
    have he : digs = [] := List.length_eq_zero_iff.mp hl0
    subst he
    wp_step
    wp_step
    rw [fb_ext_trunc d (by omega), fb_beq0 d (by omega)]
    by_cases hd0 : d = 0
    · rw [if_pos (by simp [hd0])]
      have hst : fbFracStep [] trunc fe d = ([], trunc, fe - 1) := by simp [fbFracStep, hd0]
      rw [hst] at k
      exact k _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h22])
        (by regs_simp [h23]) (by regs_simp [h24]; simp [fb_ofInt_pred]) hdg hlen
    · rw [if_neg (by simp [hd0])]
      have hst : fbFracStep [] trunc fe d = ([d], trunc, fe - 1) := by simp [fbFracStep, hd0]
      rw [hst] at k
      refine fb_step_strb0 (a := a + 1216#64) (by simp) (by simp [hrun]) hf3 (by regs_simp [h21]) ?_
        (SepStore8.of_pointsToBytes (off := 0) (v := BitVec.ofNat 8 d)
          (base := a + 1216#64) (bs := dg) (F := Q) rfl (by rw [hdg.1]; omega) (by simp)) rfl ?_
      · simp [State.readReg32, h11]
      intro m
      wp_step
      wp_step
      have hp := fbDigs_push hdg d (by simp)
      simp only [List.nil_append, List.length_nil] at hp
      refine k _ _ (by simp) (by keeps_tac hk0) (by regs_simp []; rfl)
        (by regs_simp [h23]) (by regs_simp [h24]; simp [fb_ofInt_pred]) hp (by simp)
  · rw [if_pos (by simp [hl0])]
    have he : digs.isEmpty = false := by
      cases digs with
      | nil => simp at hl0
      | cons _ _ => rfl
    exact fb_frac_tail base _ a Q dg digs trunc fe d hd he (by simp) (by simp [hrun])
      (by regs_simp [h11]) (by regs_simp [h21]) (by regs_simp [h22]) (by regs_simp [h23])
      (by regs_simp [h24]) hdg hlen
      (fun t dg' h1 h2 => k t dg' h1 (Keeps.trans (by keeps_tac hk0) h2))

theorem fbFrac_digit (inp : Input) (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int)
    (hi : i < inp.bytes.size) (hd : isDigit (byte inp i) = true) :
    fbFrac inp (n + 1) i digs trunc fe =
      fbFrac inp n (i + 1) (fbFracStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).1
        (fbFracStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).2.1
        (fbFracStep digs trunc fe (SimdJson.Model.Stage2.digitVal (byte inp i))).2.2 := by
  rw [fbFrac]
  simp only [hi, hd, decide_true, Bool.and_self, if_true, fbFracStep]
  split <;> (try split) <;> rfl

theorem fbFrac_nondigit (inp : Input) (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int)
    (hd : isDigit (byte inp i) = false) :
    fbFrac inp (n + 1) i digs trunc fe = (i, digs, trunc, fe) := by
  rw [fbFrac]; simp [hd]

/-- Where the fraction loop leaves the machine (the non-digit exit is `0x2270`). -/
def FbFracOut (base a bf : BitVec 64) (inp : Input) (s0 t : State)
    (r : Nat × List Nat × Bool × Int) (dg' : List (BitVec 8)) : Prop :=
  Keeps fbScanWs s0 t ∧ t.readReg64 .x19 = bf + BitVec.ofNat 64 r.1 ∧
  t.readReg64 .x21 = a + 1216#64 ∧ t.readReg64 .x22 = BitVec.ofNat 64 r.2.1.length ∧
  t.readReg64 .x23 = (if r.2.2.1 then 1#64 else 0#64) ∧
  t.readReg64 .x24 = BitVec.ofInt 64 r.2.2.2 ∧ FbDigs dg' r.2.1 ∧ r.2.1.length ≤ 768 ∧
  r.1 ≤ inp.bytes.size ∧
  ((inp.bytes.size = r.1 ∧ t.pc = base + 0x22e4#64) ∨
   (r.1 < inp.bytes.size ∧ isDigit (byte inp r.1) = false ∧ t.pc = base + 0x2270#64 ∧
     t.readReg64 .x10 = BitVec.zeroExtend 64 (byte inp r.1).toBitVec))

/-- **The fraction-digit loop** (`0x2218`). -/
theorem fb_frac_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a bf : BitVec 64) (inp : Input) (Q : SepProp) (s0 : State)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64)
    (h1 : s0.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q (byte inp i).toBitVec) :
    ∀ (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) (dg : List (BitVec 8)) (s : State),
      i + n = inp.bytes.size → s.pc = base + 0x2218#64 → Keeps fbScanWs s0 s →
      s.readReg64 .x19 = bf + BitVec.ofNat 64 i → s.readReg64 .x21 = a + 1216#64 →
      s.readReg64 .x22 = BitVec.ofNat 64 digs.length →
      s.readReg64 .x23 = (if trunc then 1#64 else 0#64) → s.readReg64 .x24 = BitVec.ofInt 64 fe →
      FbDigs dg digs → digs.length ≤ 768 →
      (∀ t dg', FbFracOut base a bf inp s0 t (fbFrac inp n i digs trunc fe) dg' →
        SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) →
      SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2218
  have hf1 := stage2_fetch base fb_decode_0x221c
  have hf2 := stage2_fetch base fb_decode_0x2220
  have hf3 := stage2_fetch base fb_decode_0x2224
  have hf4 := stage2_fetch base fb_decode_0x2228
  have hf5 := stage2_fetch base fb_decode_0x222c
  have hf6 := stage2_fetch base fb_decode_0x2268
  have hf7 := stage2_fetch base fb_decode_0x226c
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
    rw [show fbFrac inp 0 i digs trunc fe = (i, digs, trunc, fe) from rfl] at k
    refine k _ _ ⟨by keeps_tac hk, by regs_simp [h19], by regs_simp [h21], by regs_simp [h22],
      by regs_simp [h23], by regs_simp [h24], hdg, hlen, by simp; omega,
      Or.inl ⟨by simp; omega, by simp⟩⟩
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
      refine fb_frac_digit base _ a Q dg digs trunc fe _ hd (by simp) (by simp [hrun])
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
      · rw [fbFrac_digit inp n i digs trunc fe (by omega) hdig] at k
        exact k
    · have hnd : isDigit (byte inp i) = false := by simpa using hdig
      rw [if_pos (by simp [hnd])]
      rw [fbFrac_nondigit inp n i digs trunc fe hnd] at k
      refine k _ _ ⟨by keeps_tac hk, by regs_simp [h19], by regs_simp [h21], by regs_simp [h22],
        by regs_simp [h23], by regs_simp [h24], hdg, hlen, by simp; omega,
        Or.inr ⟨by simp; omega, hnd, by simp, by regs_simp []⟩⟩

end SimdJson.Stage2
