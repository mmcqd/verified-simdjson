import SimdJson.Proofs.Number.GenLoops
import SimdJson.Proofs.Number.Dtb

/-!
# The generic parser's scan against the specification
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- The terminator condition of `numberValue`. -/
def termR (inp : Input) (root : Bool) (q : Nat) : Bool :=
  if root then rootTerminatedAt inp q else terminatedAt inp q

theorem termR_size (inp : Input) (root : Bool) : termR inp root inp.bytes.size = root := by
  cases root <;> simp [termR, rootTerminatedAt, terminatedAt]

theorem termR_lt (inp : Input) (root : Bool) {q : Nat} (hq : q < inp.bytes.size) :
    termR inp root q = isTerminator (byte inp q) := by
  have : (q == inp.bytes.size) = false := by simp; omega
  cases root <;> simp [termR, rootTerminatedAt, terminatedAt, hq, this]

theorem isSignChar_zero : isSignChar 0 = false := by decide
theorem isExpChar_zero : isExpChar 0 = false := by decide
theorem isTerminator_zero : isTerminator 0 = false := by decide

theorem genExpPart_cases (inp : Input) (root : Bool) (d0 : Nat) (isFloat : Bool) (sig : Nat)
    (ovf : Bool) (fe : Int) (cnt i : Nat) (hi : i < inp.bytes.size) :
    (genExpPart inp root d0 isFloat sig ovf fe cnt i = .fail ∧
      (specExp inp i = none ∨ ∃ x i3, specExp inp i = some (x, i3) ∧ termR inp root i3 = false)) ∨
    (∃ (X a : Nat) (eneg : Bool) (i3 : Nat),
      specExp inp i = some ((if eneg then -(X : Int) else X), i3) ∧ termR inp root i3 = true ∧
      ExpRel a X ∧ (isExpChar (byte inp i) = false → X = 0 ∧ eneg = false) ∧
      genExpPart inp root d0 isFloat sig ovf fe cnt i =
        genChecks inp d0 (isFloat || isExpChar (byte inp i)) sig ovf
          (if eneg then fe - a else fe + a) cnt) := by
  unfold genExpPart
  by_cases hx : isExpChar (byte inp i) = true
  · simp only [hx, ite_true, Bool.or_true]
    have hspec : specExp inp i =
        (let b1 := byte inp (i + 1)
         let es := if isSignChar b1 then i + 2 else i + 1
         if (digs inp es).isEmpty then none
         else some (if b1 == 0x2d then -(decimalValue (digs inp es) : Int)
           else decimalValue (digs inp es), es + (digs inp es).length)) := by
      unfold specExp; simp [hx]
    by_cases h1 : inp.bytes.size ≤ i + 1
    · left
      simp only [h1, ite_true]
      refine ⟨by first | rfl | trivial, Or.inl ?_⟩
      rw [hspec]
      simp only [byte_ge inp h1, isSignChar_zero, Bool.false_eq_true, ite_false]
      rw [digs_nil inp (by omega)]; rfl
    · simp only [h1, ite_false]
      rw [hspec]
      dsimp only
      generalize hb1 : byte inp (i + 1) = b1
      generalize hes : (if isSignChar b1 = true then i + 2 else i + 1) = es
      have hesle : es ≤ inp.bytes.size := by
        rw [← hes]; split
        · rename_i hs
          by_cases h2 : i + 2 ≤ inp.bytes.size
          · exact h2
          · exfalso
            have : i + 1 < inp.bytes.size := by omega
            omega
        · omega
      have hE := expDigits_rel inp (inp.bytes.size - es) es 0 0 (Nat.le_refl _) (Or.inl rfl)
      generalize expDigits inp (inp.bytes.size - es) es 0 = r at hE ⊢
      obtain ⟨j, a⟩ := r
      simp only at hE ⊢
      obtain ⟨rfl, ha⟩ := hE
      rw [← decimalValue_eq_dv] at ha
      by_cases hE0 : digs inp es = []
      · left
        simp only [hE0, List.length_nil, Nat.add_zero, List.isEmpty_nil, ite_true, beq_self_eq_true,
          Bool.or_true]
        refine ⟨?_, Or.inl (by first | rfl | trivial)⟩
        split <;> first | rfl | trivial
      · have hne : (digs inp es).isEmpty = false := by simpa using hE0
        have hjle := digs_le_of_ne inp es hE0
        have hjes : (es + (digs inp es).length == es) = false := by
          have : 0 < (digs inp es).length := List.length_pos_iff.mpr hE0
          simp; omega
        simp only [hne, hjes, Bool.false_eq_true, ite_false, Bool.or_false]
        by_cases hj : inp.bytes.size ≤ es + (digs inp es).length
        · have hjeq : es + (digs inp es).length = inp.bytes.size := by omega
          simp only [hj, ite_true]
          cases root
          · left
            refine ⟨by first | rfl | trivial, Or.inr ⟨_, _, rfl, ?_⟩⟩
            rw [hjeq, termR_size]
          · right
            refine ⟨decimalValue (digs inp es), a, b1 == 0x2d, es + (digs inp es).length, ?_, ?_, ha,
              (by intro h; cases h), ?_⟩
            · cases (b1 == 0x2d) <;> rfl
            · rw [hjeq, termR_size]
            · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        · have hjlt : es + (digs inp es).length < inp.bytes.size := by omega
          simp only [hj, ite_false]
          by_cases ht : isTerminator (byte inp (es + (digs inp es).length)) = true
          · right
            refine ⟨decimalValue (digs inp es), a, b1 == 0x2d, es + (digs inp es).length, ?_, ?_, ha,
              (by intro h; cases h), ?_⟩
            · cases (b1 == 0x2d) <;> rfl
            · rw [termR_lt inp root hjlt, ht]
            · simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false]
          · left
            have ht' : isTerminator (byte inp (es + (digs inp es).length)) = false := by simpa using ht
            simp only [ht', Bool.not_false, ite_true]
            refine ⟨by first | rfl | trivial, Or.inr ⟨_, _, rfl, ?_⟩⟩
            rw [termR_lt inp root hjlt, ht']
  · have hx' : isExpChar (byte inp i) = false := by simpa using hx
    simp only [hx', Bool.false_eq_true, ite_false, Bool.or_false]
    have hspec : specExp inp i = some (0, i) := by unfold specExp; simp [hx']
    by_cases ht : isTerminator (byte inp i) = true
    · right
      refine ⟨0, 0, false, i, by rw [hspec]; rfl, by rw [termR_lt inp root hi, ht], Or.inl rfl,
        fun _ => ⟨rfl, rfl⟩, ?_⟩
      simp [ht]
    · left
      have ht' : isTerminator (byte inp i) = false := by simpa using ht
      simp only [ht', Bool.not_false, ite_true]
      exact ⟨by first | rfl | trivial, Or.inr ⟨0, i, hspec, by rw [termR_lt inp root hi, ht']⟩⟩

/-! ## `specNum` at the leaves -/

/-- The leading-zero test as `genChecks` writes it. -/
def LZ (inp : Input) (d0 : Nat) : Bool :=
  byte inp d0 == 0x30 && decide (d0 + 1 < inp.bytes.size) && isDigit (byte inp (d0 + 1))

theorem genChecks_eq (inp : Input) (d0 : Nat) (isFloat : Bool) (sig : Nat) (ovf : Bool) (fe : Int)
    (cnt : Nat) : genChecks inp d0 isFloat sig ovf fe cnt =
      if LZ inp d0 = true then .fail else if isFloat then .float sig fe cnt else .int sig ovf := rfl

theorem LZ_eq (inp : Input) (d0 : Nat) {first : UInt8} {more : List UInt8}
    (hI : digs inp d0 = first :: more) : (first == 0x30 && !more.isEmpty) = LZ inp d0 := by
  have h0 := digs_get' inp d0 0 (by rw [hI]; simp)
  simp only [Nat.add_zero] at h0
  rw [digs_cons inp h0.1 h0.2] at hI
  simp only [List.cons.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  unfold LZ
  rw [digs_step]
  by_cases h : d0 + 1 < inp.bytes.size ∧ isDigit (byte inp (d0 + 1)) = true
  · simp [h]
  · rw [if_neg h]
    by_cases h1 : d0 + 1 < inp.bytes.size
    · have : isDigit (byte inp (d0 + 1)) = false := by simpa [h1] using h
      simp [h1, this]
    · simp [h1]

theorem specNum_unfold (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) :
    specNum inp p = match digs inp d0 with
      | [] => none
      | first :: more =>
        if (first == 0x30 && !more.isEmpty) = true then none
        else
          match specFrac inp (d0 + (digs inp d0).length) with
          | none => none
          | some (F, i2) =>
            match specExp inp i2 with
            | none => none
            | some (x, i3) =>
              some ({ negative := byte inp p == 0x2d,
                      mantissa := decimalValue (digs inp d0 ++ F),
                      exponent := x - F.length,
                      integral := F.isEmpty && !isExpChar (byte inp i2) }, i3) := by
  unfold specNum; dsimp only; rw [hd0]; rfl

theorem specNum_nil (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hI : digs inp d0 = []) :
    specNum inp p = none := by
  rw [specNum_unfold inp p d0 hd0, hI]

theorem specNum_LZ (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hLZ : LZ inp d0 = true) :
    specNum inp p = none := by
  rw [specNum_unfold inp p d0 hd0]
  cases hI : digs inp d0 with
  | nil => rfl
  | cons first more => simp only; rw [LZ_eq inp d0 hI, hLZ]; rfl

theorem specNum_frac (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0)
    (hF : specFrac inp (d0 + (digs inp d0).length) = none) : specNum inp p = none := by
  rw [specNum_unfold inp p d0 hd0]
  cases hI : digs inp d0 with
  | nil => rfl
  | cons first more =>
    rw [hI] at hF; simp only [List.length_cons] at hF; simp only; split <;> simp [hF]

theorem specNum_exp (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) {F : List UInt8} {i2 : Nat}
    (hF : specFrac inp (d0 + (digs inp d0).length) = some (F, i2)) (hE : specExp inp i2 = none) :
    specNum inp p = none := by
  rw [specNum_unfold inp p d0 hd0]
  cases hI : digs inp d0 with
  | nil => rfl
  | cons first more =>
    rw [hI] at hF; simp only [List.length_cons] at hF; simp only; split <;> simp [hF, hE]

theorem specNum_some (inp : Input) (p d0 : Nat)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs inp d0 ≠ [])
    (hLZ : LZ inp d0 = false) {F : List UInt8} {i2 : Nat} {x : Int} {i3 : Nat}
    (hF : specFrac inp (d0 + (digs inp d0).length) = some (F, i2))
    (hE : specExp inp i2 = some (x, i3)) :
    specNum inp p = some ({ negative := byte inp p == 0x2d,
                            mantissa := decimalValue (digs inp d0 ++ F),
                            exponent := x - F.length,
                            integral := F.isEmpty && !isExpChar (byte inp i2) }, i3) := by
  rw [specNum_unfold inp p d0 hd0]
  cases hI : digs inp d0 with
  | nil => exact absurd hI hI0
  | cons first more =>
    rw [hI] at hF
    simp only [List.length_cons] at hF
    simp only
    rw [LZ_eq inp d0 hI, hLZ]
    simp [hF, hE]

theorem nv_of_none (inp : Input) (p : Nat) (root : Bool) (hp : p < inp.bytes.size)
    (h : specNum inp p = none) : numberValue inp p root = none := by
  rw [numberValue_eq_spec inp p root hp, h]; rfl

theorem nv_of_term (inp : Input) (p : Nat) (root : Bool) (hp : p < inp.bytes.size)
    {n : JsonNumber} {q : Nat} (h : specNum inp p = some (n, q)) (hT : termR inp root q = false) :
    numberValue inp p root = none := by
  rw [numberValue_eq_spec inp p root hp, h]
  simp only [Option.bind_some]
  rw [show (if root = true then rootTerminatedAt inp q else terminatedAt inp q) = termR inp root q
    from rfl, hT]
  rfl

/-! ## The scan -/

/-- What the generic scan returns, against the specification: a failure where the model has no
    terminated number, or an integer / a float whose accumulators describe the model's number. -/
def GenOK (inp : Input) (p : Nat) (root : Bool) (g : GenScan) : Prop :=
  (g = .fail ∧ numberValue inp p root = none) ∨
  (∃ (n : JsonNumber) (q T : Nat), specNum inp p = some (n, q) ∧ termR inp root q = true ∧
    n = { negative := byte inp p == 0x2d, mantissa := T, exponent := 0, integral := true } ∧
    g = .int (T % 2 ^ 64) (decide (2 ^ 64 ≤ T))) ∨
  (∃ (n : JsonNumber) (q V F sig : Nat) (fe : Int) (cnt X a : Nat) (eneg : Bool),
    specNum inp p = some (n, q) ∧ termR inp root q = true ∧
    n = { negative := byte inp p == 0x2d, mantissa := V,
          exponent := (if eneg then -(X : Int) else X) - F, integral := false } ∧
    FracInv V F sig fe cnt ∧ fe ≤ 0 ∧ F ≤ inp.bytes.size ∧ ExpRel a X ∧
    g = .float sig (if eneg then fe - a else fe + a) cnt)

theorem close_fail (inp : Input) (p : Nat) (root : Bool) (h : numberValue inp p root = none) :
    GenOK inp p root .fail := Or.inl ⟨rfl, h⟩

theorem close_int (inp : Input) (p d0 : Nat) (root : Bool) (hp : p < inp.bytes.size)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs inp d0 ≠ [])
    {i2 i3 : Nat} (hF : specFrac inp (d0 + (digs inp d0).length) = some ([], i2))
    (hE : specExp inp i2 = some (0, i3)) (hx : isExpChar (byte inp i2) = false)
    (hT : termR inp root i3 = true) (fe : Int) (cnt : Nat) :
    GenOK inp p root (genChecks inp d0 false (decimalValue (digs inp d0) % 2 ^ 64)
      (decide (2 ^ 64 ≤ decimalValue (digs inp d0))) fe cnt) := by
  rw [genChecks_eq]
  cases hLZ : LZ inp d0
  · simp only [Bool.false_eq_true, ite_false]
    right; left
    refine ⟨_, i3, decimalValue (digs inp d0), specNum_some inp p d0 hd0 hI0 hLZ hF hE, hT, ?_, rfl⟩
    simp [hx]
  · simp only [ite_true]
    exact close_fail inp p root (nv_of_none inp p root hp (specNum_LZ inp p d0 hd0 hLZ))

theorem close_float (inp : Input) (p d0 : Nat) (root : Bool) (hp : p < inp.bytes.size)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs inp d0 ≠ [])
    {F : List UInt8} {i2 i3 X a : Nat} {eneg : Bool}
    (hF : specFrac inp (d0 + (digs inp d0).length) = some (F, i2))
    (hE : specExp inp i2 = some ((if eneg then -(X : Int) else X), i3))
    (hfl : F ≠ [] ∨ isExpChar (byte inp i2) = true)
    (hT : termR inp root i3 = true) {sig : Nat} {ovf : Bool} {fe : Int} {cnt : Nat}
    (hInv : FracInv (decimalValue (digs inp d0 ++ F)) F.length sig fe cnt) (hfe : fe ≤ 0)
    (hFl : F.length ≤ inp.bytes.size) (ha : ExpRel a X) (fe' : Int)
    (hfe' : fe' = if eneg then fe - a else fe + a) :
    GenOK inp p root (genChecks inp d0 true sig ovf fe' cnt) := by
  subst hfe'
  rw [genChecks_eq]
  cases hLZ : LZ inp d0
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    right; right
    refine ⟨_, i3, _, F.length, sig, fe, cnt, X, a, eneg,
      specNum_some inp p d0 hd0 hI0 hLZ hF hE, hT, ?_, hInv, hfe, hFl, ha, rfl⟩
    have : (F.isEmpty && !isExpChar (byte inp i2)) = false := by
      rcases hfl with h | h
      · have : F.isEmpty = false := by simpa using h
        simp [this]
      · simp [h]
    rw [this]
  · simp only [ite_true]
    exact close_fail inp p root (nv_of_none inp p root hp (specNum_LZ inp p d0 hd0 hLZ))

theorem nv_none_of_term (inp : Input) (p d0 : Nat) (root : Bool) (hp : p < inp.bytes.size)
    (hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs inp d0 ≠ [])
    {F : List UInt8} {i2 : Nat} {x : Int} {i3 : Nat}
    (hF : specFrac inp (d0 + (digs inp d0).length) = some (F, i2))
    (hE : specExp inp i2 = some (x, i3)) (hT : termR inp root i3 = false) :
    numberValue inp p root = none := by
  cases hLZ : LZ inp d0
  · exact nv_of_term inp p root hp (specNum_some inp p d0 hd0 hI0 hLZ hF hE) hT
  · exact nv_of_none inp p root hp (specNum_LZ inp p d0 hd0 hLZ)

theorem digs_all (inp : Input) (i : Nat) : ∀ x ∈ digs inp i, isDigit x = true := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have := digs_get' inp i k hk
  have hc : (digs inp i)[k] = byte inp (i + k) := by
    clear hx
    induction k generalizing i with
    | zero =>
      have h0 := digs_get' inp i 0 hk
      simp only [Nat.add_zero] at h0
      simp only [digs_cons inp h0.1 h0.2, List.getElem_cons_zero, Nat.add_zero]
    | succ k ih =>
      have h0 := digs_get' inp i 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hk' : k < (digs inp (i + 1)).length := by
        rw [digs_cons inp h0.1 h0.2] at hk; simpa using hk
      have := ih (i + 1) hk' (digs_get' inp (i + 1) k hk')
      simp only [digs_cons inp h0.1 h0.2, List.getElem_cons_succ]
      rw [this]; congr 1; omega
  rw [hc]; exact this.2

theorem genFrac_fe_le (inp : Input) : ∀ (fuel i sig : Nat) (fe : Int) (cnt : Nat),
    (genFrac inp fuel i sig fe cnt).2.2.1 ≤ fe
  | 0, i, sig, fe, cnt => by simp [genFrac]
  | fuel + 1, i, sig, fe, cnt => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · rw [genFrac_step inp fuel i sig fe cnt hc]
      refine Int.le_trans (genFrac_fe_le inp fuel _ _ _ _) ?_
      unfold fracStep
      split
      · exact Int.le_refl _
      · split
        · split <;> (simp only; omega)
        · simp only; omega
    · have : (decide (i < inp.bytes.size) && isDigit (byte inp i)) = false := by
        by_cases hi : i < inp.bytes.size
        · simpa [hi] using hc
        · simp [hi]
      simp only [genFrac, this]
      exact Int.le_refl _

theorem fracInv_init (T len : Nat) (hT : T < 10 ^ len) :
    FracInv T 0 (T % 2 ^ 64) 0 (if 19 < len then 20 else if (T % 2 ^ 64 == 0) = true then 0 else len) := by
  by_cases h : 19 < len
  · simp only [h, ite_true]; exact ⟨by decide, fun h => absurd h (by decide)⟩
  · simp only [h, ite_false]
    have hle : 10 ^ len ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmod : T % 2 ^ 64 = T := Nat.mod_eq_of_lt (by have := pow10_19_lt; omega)
    rw [hmod]
    by_cases h0 : T = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true]
      exact ⟨by decide, fun _ => ⟨by decide, fun _ => rfl, 0, by simp, by simp, fun _ => rfl⟩⟩
    · have : (T == 0) = false := by simpa using h0
      simp only [this, Bool.false_eq_true, ite_false]
      refine ⟨by omega, fun _ => ⟨hT, fun hl => ?_, 0, by simp, by simp, fun _ => rfl⟩⟩
      subst hl; simp at hT; omega

theorem genScan_ok (inp : Input) (p : Nat) (root : Bool) (hp : p < inp.bytes.size) :
    GenOK inp p root (genScan inp p root) := by
  unfold genScan
  dsimp only
  generalize hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) = d0
  have hd0le : d0 ≤ inp.bytes.size := by rw [← hd0]; split <;> omega
  have hG := genInt_eq inp (inp.bytes.size - d0) d0 0 (Nat.le_refl _)
  simp only [Nat.zero_mod, Nat.not_le.mpr (Nat.two_pow_pos 64), decide_false] at hG
  rw [hG]
  dsimp only
  rw [← decimalValue_eq_dv]
  by_cases hI0 : digs inp d0 = []
  · have : (d0 + (digs inp d0).length == d0) = true := by simp [hI0]
    simp only [this, ite_true]
    exact close_fail inp p root (nv_of_none inp p root hp (specNum_nil inp p d0 hd0 hI0))
  have hlen : 0 < (digs inp d0).length := List.length_pos_iff.mpr hI0
  have hne : (d0 + (digs inp d0).length == d0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ite_false]
  have hi1le := digs_le_of_ne inp d0 hI0
  have hTlt : decimalValue (digs inp d0) < 10 ^ (digs inp d0).length := by
    rw [decimalValue_eq_dv]; exact dv_lt _ (digs_all inp d0)
  have hsub : d0 + (digs inp d0).length - d0 = (digs inp d0).length := by omega
  rw [hsub]
  generalize hi1 : d0 + (digs inp d0).length = i1 at *
  by_cases hs : inp.bytes.size ≤ i1
  · have hi1eq : i1 = inp.bytes.size := by omega
    simp only [hs, ite_true]
    have hb : byte inp i1 = 0 := byte_ge inp hs
    have hF : specFrac inp i1 = some ([], i1) := by unfold specFrac; simp [hb]
    have hE : specExp inp i1 = some (0, i1) := by unfold specExp; simp [hb, isExpChar_zero]
    have hx : isExpChar (byte inp i1) = false := by rw [hb]; rfl
    cases root
    · simp only [Bool.not_false, ite_true]
      exact close_fail inp p false (nv_none_of_term inp p d0 false hp hd0 hI0 (by rw [hi1]; exact hF)
        hE (by rw [hi1eq, termR_size]))
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact close_int inp p d0 true hp hd0 hI0 (by rw [hi1]; exact hF) hE hx
        (by rw [hi1eq, termR_size]) 0 0
  · have hi1lt : i1 < inp.bytes.size := by omega
    simp only [hs, ite_false]
    have hInv0 := fracInv_init (decimalValue (digs inp d0)) (digs inp d0).length hTlt
    by_cases hdot : (byte inp i1 == 0x2e) = true
    · simp only [hdot, ite_true]
      have hFr := genFrac_inv inp (inp.bytes.size - (i1 + 1)) (i1 + 1) _ 0 _ _ 0 (Nat.le_refl _) hInv0
      have hfe := genFrac_fe_le inp (inp.bytes.size - (i1 + 1)) (i1 + 1)
        (decimalValue (digs inp d0) % 2 ^ 64) 0
        (if 19 < (digs inp d0).length then 20
          else if (decimalValue (digs inp d0) % 2 ^ 64 == 0) = true then 0 else (digs inp d0).length)
      generalize genFrac inp (inp.bytes.size - (i1 + 1)) (i1 + 1)
        (decimalValue (digs inp d0) % 2 ^ 64) 0
        (if 19 < (digs inp d0).length then 20
          else if (decimalValue (digs inp d0) % 2 ^ 64 == 0) = true then 0 else (digs inp d0).length)
        = r at hFr hfe ⊢
      obtain ⟨j, sig, fe, cnt⟩ := r
      dsimp only at hFr hfe ⊢
      obtain ⟨rfl, hInv⟩ := hFr
      have hspecF : specFrac inp i1 = if (digs inp (i1 + 1)).isEmpty then none
          else some (digs inp (i1 + 1), i1 + 1 + (digs inp (i1 + 1)).length) := by
        unfold specFrac; simp [hdot]
      by_cases hF0 : digs inp (i1 + 1) = []
      · have hFn : specFrac inp i1 = none := by rw [hspecF, hF0]; rfl
        have hnv := nv_of_none inp p root hp (specNum_frac inp p d0 hd0 (by rw [hi1]; exact hFn))
        simp only [hF0, List.length_nil, Nat.add_zero, beq_self_eq_true, Bool.or_true, ite_true]
        split <;> exact close_fail inp p root hnv
      · have hFs : specFrac inp i1 = some (digs inp (i1 + 1), i1 + 1 + (digs inp (i1 + 1)).length) := by
          rw [hspecF]; simp [hF0]
        have hjle := digs_le_of_ne inp (i1 + 1) hF0
        have hjne : (i1 + 1 + (digs inp (i1 + 1)).length == i1 + 1) = false := by
          have : 0 < (digs inp (i1 + 1)).length := List.length_pos_iff.mpr hF0
          simp; omega
        have hInv' : FracInv (decimalValue (digs inp d0 ++ digs inp (i1 + 1)))
            (digs inp (i1 + 1)).length sig fe cnt := by
          rw [decimalValue_eq_dv, dv_append, ← decimalValue_eq_dv]
          simpa using hInv
        simp only [hjne, Bool.or_false, Bool.false_eq_true, ite_false]
        by_cases hj : inp.bytes.size ≤ i1 + 1 + (digs inp (i1 + 1)).length
        · have hjeq : i1 + 1 + (digs inp (i1 + 1)).length = inp.bytes.size := by omega
          simp only [hj, ite_true]
          have hb : byte inp (i1 + 1 + (digs inp (i1 + 1)).length) = 0 := byte_ge inp hj
          have hE : specExp inp (i1 + 1 + (digs inp (i1 + 1)).length) =
              some ((if false = true then -((0 : Nat) : Int) else ((0 : Nat) : Int)),
                i1 + 1 + (digs inp (i1 + 1)).length) := by
            unfold specExp; simp [hb, isExpChar_zero]
          cases root
          · simp only [Bool.not_false, ite_true]
            exact close_fail inp p false (nv_none_of_term inp p d0 false hp hd0 hI0
              (by rw [hi1]; exact hFs) hE (by rw [hjeq, termR_size]))
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            exact close_float inp p d0 true hp hd0 hI0 (by rw [hi1]; exact hFs) hE (Or.inl hF0)
              (by rw [hjeq, termR_size]) hInv' hfe (by omega) (Or.inl rfl) fe (by simp)
        · have hjlt : i1 + 1 + (digs inp (i1 + 1)).length < inp.bytes.size := by omega
          simp only [hj, ite_false]
          rcases genExpPart_cases inp root d0 true sig (decide (2 ^ 64 ≤ decimalValue (digs inp d0)))
            fe cnt _ hjlt with ⟨hg, hsp⟩ | ⟨X, a, eneg, i3, hE, hT, ha, _, hg⟩
          · rw [hg]
            rcases hsp with hE | ⟨x, i3, hE, hT⟩
            · exact close_fail inp p root (nv_of_none inp p root hp
                (specNum_exp inp p d0 hd0 (by rw [hi1]; exact hFs) hE))
            · exact close_fail inp p root (nv_none_of_term inp p d0 root hp hd0 hI0
                (by rw [hi1]; exact hFs) hE hT)
          · rw [hg]
            simp only [Bool.true_or]
            exact close_float inp p d0 root hp hd0 hI0 (by rw [hi1]; exact hFs) hE (Or.inl hF0)
              hT hInv' hfe (by omega) ha _ rfl
    · have hdot' : (byte inp i1 == 0x2e) = false := by simpa using hdot
      simp only [hdot', Bool.false_eq_true, ite_false]
      have hFs : specFrac inp i1 = some ([], i1) := by unfold specFrac; simp [hdot']
      rcases genExpPart_cases inp root d0 false (decimalValue (digs inp d0) % 2 ^ 64)
        (decide (2 ^ 64 ≤ decimalValue (digs inp d0))) 0 _ i1 hi1lt with
        ⟨hg, hsp⟩ | ⟨X, a, eneg, i3, hE, hT, ha, hnx, hg⟩
      · rw [hg]
        rcases hsp with hE | ⟨x, i3, hE, hT⟩
        · exact close_fail inp p root (nv_of_none inp p root hp
            (specNum_exp inp p d0 hd0 (by rw [hi1]; exact hFs) hE))
        · exact close_fail inp p root (nv_none_of_term inp p d0 root hp hd0 hI0
            (by rw [hi1]; exact hFs) hE hT)
      · rw [hg]
        by_cases hx : isExpChar (byte inp i1) = true
        · simp only [hx, Bool.false_or]
          exact close_float inp p d0 root hp hd0 hI0 (by rw [hi1]; exact hFs) hE (Or.inr hx)
            hT (by simpa using hInv0) (Int.le_refl _) (by simp) ha _ rfl
        · have hx' : isExpChar (byte inp i1) = false := by simpa using hx
          obtain ⟨rfl, rfl⟩ := hnx hx'
          have ha0 : a = 0 := by
            rcases ha with h | ⟨_, h⟩
            · exact h
            · exact absurd h (by decide)
          subst ha0
          simp only [hx', Bool.false_or]
          exact close_int inp p d0 root hp hd0 hI0 (by rw [hi1]; exact hFs) (by simpa using hE) hx'
            hT _ _

end SimdJson.Proofs.Number
