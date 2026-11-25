import SimdJson.Proofs.Fallback.RoundBase
import SimdJson.Model.Stage2Number

/-!
# Rounding to binary64 as a function of the rational value

Facts about the specification's `binary64Bits a b` (the double nearest `a / b`) used by the exact
fallback's proof:

* it depends only on the rational `a / b` (`bits_congr`);
* two rationals with no rounding boundary between them round alike (`bits_eq_of_noBoundary`); a
  boundary is `c · 2^(t-1)` with `c < 2^54`, `t ≥ -1074` (the midpoints between adjacent doubles,
  the powers of two where the quantum changes, the zero threshold `2^-1075`, the overflow
  threshold);
* the kernel's long-division rounding `bigRound` computes it (`bigRound_eq_dec`).

Rationals are never formed: every comparison is a cross-multiplied inequality of naturals, and a
comparison with `2^t` (`t : Int`) is `X · 2^p ≤ Y · 2^r` with `p, r` built from `t.toNat` and
`(-t).toNat`; `le_shift`/`lt_shift` move between such forms.
-/

namespace SimdJson.Proofs.Fallback

open SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2

/-! ## Moving powers of two -/

theorem le_shift {X Y p r p' r' : Nat} (h : X * 2 ^ p ≤ Y * 2 ^ r) (hs : p' + r ≤ p + r') :
    X * 2 ^ p' ≤ Y * 2 ^ r' := by
  have h1 : X * 2 ^ p' * 2 ^ r ≤ X * 2 ^ p * 2 ^ r' := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
  have h2 : X * 2 ^ p * 2 ^ r' ≤ Y * 2 ^ r * 2 ^ r' := Nat.mul_le_mul_right _ h
  rw [Nat.mul_right_comm Y] at h2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) (Nat.two_pow_pos r)

theorem lt_shift {X Y p r p' r' : Nat} (h : X * 2 ^ p < Y * 2 ^ r) (hs : p' + r ≤ p + r') :
    X * 2 ^ p' < Y * 2 ^ r' := by
  have h1 : X * 2 ^ p' * 2 ^ r ≤ X * 2 ^ p * 2 ^ r' := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)
  have h2 : X * 2 ^ p * 2 ^ r' < Y * 2 ^ r * 2 ^ r' :=
    Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos r')
  rw [Nat.mul_right_comm Y] at h2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)

/-! ## Carrying bounds between two fractions `a/b ≤ a'/b'` -/

/-- A lower bound `P/Q ≤ a/b` holds for `a'/b' ≥ a/b`. -/
theorem tr_le {a b a' b' P Q : Nat} (hb : 0 < b) (h : a * b' ≤ a' * b) (hx : b * P ≤ a * Q) :
    b' * P ≤ a' * Q := by
  apply Nat.le_of_mul_le_mul_right _ hb
  calc b' * P * b = b * P * b' := by ac_rfl
    _ ≤ a * Q * b' := Nat.mul_le_mul_right _ hx
    _ = Q * (a * b') := by ac_rfl
    _ ≤ Q * (a' * b) := Nat.mul_le_mul_left _ h
    _ = a' * Q * b := by ac_rfl

/-- An upper bound `a'/b' ≤ P/Q` holds for `a/b ≤ a'/b'`. -/
theorem tr_le' {a b a' b' P Q : Nat} (hb' : 0 < b') (h : a * b' ≤ a' * b)
    (hx : a' * Q ≤ b' * P) : a * Q ≤ b * P := by
  apply Nat.le_of_mul_le_mul_right _ hb'
  calc a * Q * b' = Q * (a * b') := by ac_rfl
    _ ≤ Q * (a' * b) := Nat.mul_le_mul_left _ h
    _ = a' * Q * b := by ac_rfl
    _ ≤ b' * P * b := Nat.mul_le_mul_right _ hx
    _ = b * P * b' := by ac_rfl

/-- A strict upper bound `a'/b' < P/Q` holds for `a/b ≤ a'/b'`. -/
theorem tr_lt {a b a' b' P Q : Nat} (hb : 0 < b) (h : a * b' ≤ a' * b)
    (hx : a' * Q < b' * P) : a * Q < b * P := by
  refine Nat.lt_of_not_le fun hc => ?_
  exact absurd (tr_le hb h hc) (Nat.not_le_of_lt hx)

/-! ## `floorLog2` -/

theorem fl_lo {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    b * 2 ^ (floorLog2 a b).toNat ≤ a * 2 ^ (-(floorLog2 a b)).toNat := by
  obtain ⟨ha1, _⟩ := log2_bounds ha
  obtain ⟨_, hb2⟩ := log2_bounds hb
  rcases floorLog2_cases a b with ⟨hc, hf⟩ | ⟨_, hf⟩
  · rw [hf]
    have := (atLeastTwoPow_iff a b _).1 hc
    unfold sA sB at this
    exact this
  · rw [hf]
    have h : b * 2 ^ a.log2 ≤ a * 2 ^ (b.log2 + 1) :=
      calc b * 2 ^ a.log2 ≤ 2 ^ (b.log2 + 1) * 2 ^ a.log2 :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hb2)
        _ = 2 ^ a.log2 * 2 ^ (b.log2 + 1) := Nat.mul_comm _ _
        _ ≤ a * 2 ^ (b.log2 + 1) := Nat.mul_le_mul_right _ ha1
    exact le_shift h (by omega)

theorem fl_hi {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a * 2 ^ (-(floorLog2 a b + 1)).toNat < b * 2 ^ (floorLog2 a b + 1).toNat := by
  obtain ⟨_, ha2⟩ := log2_bounds ha
  obtain ⟨hb1, _⟩ := log2_bounds hb
  rcases floorLog2_cases a b with ⟨_, hf⟩ | ⟨hc, hf⟩
  · rw [hf]
    have h : a * 2 ^ b.log2 < b * 2 ^ (a.log2 + 1) :=
      calc a * 2 ^ b.log2 < 2 ^ (a.log2 + 1) * 2 ^ b.log2 :=
            Nat.mul_lt_mul_of_pos_right ha2 (Nat.two_pow_pos _)
        _ = 2 ^ b.log2 * 2 ^ (a.log2 + 1) := Nat.mul_comm _ _
        _ ≤ b * 2 ^ (a.log2 + 1) := Nat.mul_le_mul_right _ hb1
    exact lt_shift h (by omega)
  · rw [hf, show (a.log2 : Int) - b.log2 - 1 + 1 = (a.log2 : Int) - b.log2 by omega]
    have hc' : ¬ sB b ((a.log2 : Int) - b.log2) ≤ sA a ((a.log2 : Int) - b.log2) := by
      rw [← atLeastTwoPow_iff, hc]; simp
    unfold sA sB at hc'
    exact Nat.lt_of_not_le hc'

theorem fl_unique {a b : Nat} (ha : 0 < a) (hb : 0 < b) (j : Int)
    (h1 : b * 2 ^ j.toNat ≤ a * 2 ^ (-j).toNat)
    (h2 : a * 2 ^ (-(j + 1)).toNat < b * 2 ^ (j + 1).toNat) : floorLog2 a b = j := by
  have l := fl_lo ha hb
  have u := fl_hi ha hb
  rcases Int.lt_trichotomy (floorLog2 a b) j with h | h | h
  · have := lt_shift u (p' := (-j).toNat) (r' := j.toNat) (by omega)
    exact absurd h1 (Nat.not_le_of_lt this)
  · exact h
  · have := lt_shift h2 (p' := (-(floorLog2 a b)).toNat) (r' := (floorLog2 a b).toNat)
      (by omega)
    exact absurd l (Nat.not_le_of_lt this)

/-! ## `roundHalfEven` -/

theorem rhe_mul (A B m : Nat) (hm : 0 < m) :
    roundHalfEven (A * m) (B * m) = roundHalfEven A B := by
  unfold roundHalfEven
  rw [Nat.mul_div_mul_right _ _ hm, Nat.mul_mod_mul_right]
  have e : 2 * (A % B * m) = 2 * (A % B) * m := (Nat.mul_assoc _ _ _).symm
  simp only [e, Nat.mul_lt_mul_right hm, gt_iff_lt]

theorem rhe_congr {A B A' B' : Nat} (hB : 0 < B) (hB' : 0 < B') (h : A * B' = A' * B) :
    roundHalfEven A B = roundHalfEven A' B' := by
  rw [← rhe_mul A B B' hB', ← rhe_mul A' B' B hB, h, Nat.mul_comm B B']

theorem rhe_bounds (A B : Nat) (hB : 0 < B) :
    2 * A ≤ 2 * (roundHalfEven A B * B) + B ∧ 2 * (roundHalfEven A B * B) ≤ 2 * A + B := by
  have hd := Nat.div_add_mod A B
  have hr := Nat.mod_lt A hB
  have e : (A / B + 1) * B = A / B * B + B := Nat.succ_mul _ _
  have e2 : B * (A / B) = A / B * B := Nat.mul_comm _ _
  unfold roundHalfEven
  rw [e2] at hd
  generalize A / B = q at *
  generalize A % B = r at *
  simp only [beq_iff_eq]
  repeat' split
  all_goals (try rw [e]); omega

theorem rhe_le_succ (A B : Nat) : roundHalfEven A B ≤ A / B + 1 := by
  unfold roundHalfEven
  simp only [beq_iff_eq]
  repeat' split
  all_goals omega

/-- The model's rounding of the quotient is `roundHalfEven`. -/
theorem q_eq_rhe (X Y : Nat) :
    (if Y < 2 * (X % Y) ∨ (2 * (X % Y) = Y ∧ X / Y % 2 = 1) then X / Y + 1 else X / Y) =
      roundHalfEven X Y := by
  unfold roundHalfEven
  generalize X / Y = q
  generalize X % Y = r
  simp only [beq_iff_eq]
  repeat' split
  all_goals omega

/-! ## Only the rational matters -/

theorem bits_congr {a b a' b' : Nat} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (h : a * b' = a' * b) : binary64Bits a b = binary64Bits a' b' := by
  have hf : floorLog2 a' b' = floorLog2 a b := by
    apply fl_unique ha' hb'
    · exact tr_le hb (Nat.le_of_eq h) (fl_lo ha hb)
    · exact tr_lt hb' (Nat.le_of_eq h.symm) (fl_hi ha hb)
  have hs : ∀ x y : Nat, roundHalfEven (a * 2 ^ x) (b * 2 ^ y) =
      roundHalfEven (a' * 2 ^ x) (b' * 2 ^ y) := fun x y => by
    apply rhe_congr (Nat.mul_pos hb (Nat.two_pow_pos _)) (Nat.mul_pos hb' (Nat.two_pow_pos _))
    calc a * 2 ^ x * (b' * 2 ^ y) = (a * b') * (2 ^ x * 2 ^ y) := by ac_rfl
      _ = (a' * b) * (2 ^ x * 2 ^ y) := by rw [h]
      _ = a' * 2 ^ x * (b * 2 ^ y) := by ac_rfl
  unfold binary64Bits
  simp only [hf, hs]

/-! ## No boundary between two rationals: they round alike -/

/-- No rounding boundary `c · 2^(t-1)` (`c < 2^54`, `t ≥ -1074`) lies in `[a/b, a'/b']`. -/
def NoBoundary (a b a' b' : Nat) : Prop :=
  ∀ (c : Nat) (t : Int), c < 2 ^ 54 → -1074 ≤ t →
    2 * (a * 2 ^ (-t).toNat) ≤ c * (b * 2 ^ t.toNat) →
    c * (b' * 2 ^ t.toNat) ≤ 2 * (a' * 2 ^ (-t).toNat) → False

theorem rhe_eq_of_noBoundary {A B A' B' : Nat} (hB : 0 < B) (hB' : 0 < B')
    (hle : A * B' ≤ A' * B) (hlt : A' < 2 ^ 53 * B')
    (hnb : ∀ c, c < 2 ^ 54 → 2 * A ≤ c * B → c * B' ≤ 2 * A' → False) :
    roundHalfEven A B = roundHalfEven A' B' := by
  obtain ⟨b1, b2⟩ := rhe_bounds A B hB
  obtain ⟨b1', b2'⟩ := rhe_bounds A' B' hB'
  generalize roundHalfEven A B = s at *
  generalize roundHalfEven A' B' = s' at *
  have odd : ∀ (x Y : Nat), (2 * x + 1) * Y = 2 * (x * Y) + Y := fun x Y => by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  -- `c · B' ≤ 2 A'` bounds `c`
  have cbound : ∀ c, c * B' ≤ 2 * A' → c < 2 ^ 54 := fun c hc => by
    have : c * B' < 2 ^ 54 * B' := by
      calc c * B' ≤ 2 * A' := hc
        _ < 2 * (2 ^ 53 * B') := by omega
        _ = 2 ^ 54 * B' := by rw [← Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right this
  rcases Nat.lt_trichotomy s s' with h | h | h
  · exfalso
    have m : (s + 1) * B' ≤ s' * B' := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at m
    have hc2 : (2 * s + 1) * B' ≤ 2 * A' := by rw [odd]; omega
    exact hnb (2 * s + 1) (cbound _ hc2) (by rw [odd]; omega) hc2
  · exact h
  · exfalso
    have m : (s' + 1) * B ≤ s * B := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at m
    have h1 : (2 * s' + 1) * B ≤ 2 * A := by rw [odd]; omega
    have h2 : 2 * A' ≤ (2 * s' + 1) * B' := by rw [odd]; omega
    have k1 : A * 2 ≤ B * (2 * s' + 1) :=
      tr_le' hB' hle (by rw [Nat.mul_comm A', Nat.mul_comm B']; exact h2)
    have k2 : B' * (2 * s' + 1) ≤ A' * 2 :=
      tr_le hB hle (by rw [Nat.mul_comm B, Nat.mul_comm A]; exact h1)
    rw [Nat.mul_comm B', Nat.mul_comm A'] at k2
    rw [Nat.mul_comm A, Nat.mul_comm B] at k1
    exact hnb (2 * s' + 1) (cbound _ k2) k1 k2

theorem bits_eq_of_noBoundary {a b a' b' : Nat} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (hle : a * b' ≤ a' * b) (hnb : NoBoundary a b a' b') :
    binary64Bits a b = binary64Bits a' b' := by
  have L := fl_lo ha hb
  have U := fl_hi ha hb
  have L' := fl_lo ha' hb'
  have U' := fl_hi ha' hb'
  obtain ⟨f, hf⟩ : ∃ f, floorLog2 a b = f := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', floorLog2 a' b' = f' := ⟨_, rfl⟩
  rw [hf] at L U
  rw [hf'] at L' U'
  have hff : f ≤ f' := by
    refine Int.not_lt.1 fun hlt => ?_
    have u2 := tr_lt hb hle U'
    have := lt_shift u2 (p' := (-f).toNat) (r' := f.toNat) (by omega)
    exact absurd L (Nat.not_le_of_lt this)
  have hk : max (f - 52) (-1074) = max (f' - 52) (-1074) := by
    rcases Int.lt_or_eq_of_le hff with hlt | heq
    · by_cases hbig : -1075 ≤ f'
      · exfalso
        apply hnb 1 (f' + 1) (by decide) (by omega)
        · have := lt_shift U (p' := (-(f' + 1)).toNat + 1) (r' := (f' + 1).toNat) (by omega)
          rw [Nat.pow_succ] at this
          calc 2 * (a * 2 ^ (-(f' + 1)).toNat) = a * (2 ^ (-(f' + 1)).toNat * 2) := by ac_rfl
            _ ≤ b * 2 ^ (f' + 1).toNat := Nat.le_of_lt this
            _ = 1 * (b * 2 ^ (f' + 1).toNat) := (Nat.one_mul _).symm
        · have := le_shift L' (p' := (f' + 1).toNat) (r' := (-(f' + 1)).toNat + 1) (by omega)
          rw [Nat.pow_succ] at this
          calc 1 * (b' * 2 ^ (f' + 1).toNat) = b' * 2 ^ (f' + 1).toNat := Nat.one_mul _
            _ ≤ a' * (2 ^ (-(f' + 1)).toNat * 2) := this
            _ = 2 * (a' * 2 ^ (-(f' + 1)).toNat) := by ac_rfl
      · omega
    · rw [heq]
  obtain ⟨k, hkdef⟩ : ∃ k, max (f - 52) (-1074) = k := ⟨_, rfl⟩
  have hk' : max (f' - 52) (-1074) = k := hk ▸ hkdef
  have hs : roundHalfEven (a * 2 ^ (-k).toNat) (b * 2 ^ k.toNat) =
      roundHalfEven (a' * 2 ^ (-k).toNat) (b' * 2 ^ k.toNat) := by
    apply rhe_eq_of_noBoundary (Nat.mul_pos hb (Nat.two_pow_pos _))
      (Nat.mul_pos hb' (Nat.two_pow_pos _))
    · calc a * 2 ^ (-k).toNat * (b' * 2 ^ k.toNat)
            = (a * b') * (2 ^ (-k).toNat * 2 ^ k.toNat) := by ac_rfl
        _ ≤ (a' * b) * (2 ^ (-k).toNat * 2 ^ k.toNat) := Nat.mul_le_mul_right _ hle
        _ = a' * 2 ^ (-k).toNat * (b * 2 ^ k.toNat) := by ac_rfl
    · have := lt_shift U' (p' := (-k).toNat) (r' := k.toNat + 53) (by omega)
      calc a' * 2 ^ (-k).toNat < b' * 2 ^ (k.toNat + 53) := this
        _ = 2 ^ 53 * (b' * 2 ^ k.toNat) := by rw [Nat.pow_add]; ac_rfl
    · intro c hc h1 h2
      exact hnb c k hc (by omega) h1 h2
  unfold binary64Bits
  simp only [hf, hf', hkdef, hk', hs]

/-! ## The double nearest `n · 10^e` -/

/-- The bits (sign aside) of the double nearest `n · 10^e`, `none` if infinite. -/
def dec (n : Nat) (e : Int) : Option Nat := binary64Bits (n * 10 ^ e.toNat) (10 ^ (-e).toNat)

theorem ten_pos (k : Nat) : 0 < 10 ^ k := Nat.pow_pos (by decide)

theorem nearestBits_dec (n : Nat) (e : Int) (h : 0 < n) : nearestBits n e = dec n e := by
  unfold nearestBits decimalToBinary64 dec
  have h0 : (n == 0) = false := by simp; omega
  simp only [h0, Bool.false_eq_true, if_false, Option.map_map]
  cases hb : binary64Bits (n * 10 ^ e.toNat) (10 ^ (-e).toNat) with
  | none => rfl
  | some v =>
    have := binary64Bits_lt hb
    simp only [Option.map_some, Function.comp, Nat.zero_add, UInt64.toNat_ofNat]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)

theorem dec_scale (n j : Nat) (e : Int) (hn : 0 < n) : dec (n * 10 ^ j) e = dec n (e + j) := by
  unfold dec
  apply bits_congr (Nat.mul_pos (Nat.mul_pos hn (ten_pos _)) (ten_pos _)) (ten_pos _)
    (Nat.mul_pos hn (ten_pos _)) (ten_pos _)
  simp only [Nat.mul_assoc, ← Nat.pow_add]
  congr 2
  omega

theorem dec_huge {w j : Nat} {E : Int} (hw : 10 ^ j ≤ w) (h : 310 ≤ E + j) : dec w E = none := by
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (ten_pos j) hw
  unfold dec
  apply binary64Bits_huge (Nat.mul_pos hw0 (ten_pos _)) (ten_pos _)
  have p : (2 : Nat) ^ 1024 ≤ 10 ^ 310 := by decide +kernel
  by_cases hE : 0 ≤ E
  · rw [show (-E).toNat = 0 by omega, Nat.pow_zero, Nat.one_mul]
    calc 2 ^ 1024 ≤ 10 ^ 310 := p
      _ ≤ 10 ^ (j + E.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 10 ^ j * 10 ^ E.toNat := Nat.pow_add _ _ _
      _ ≤ w * 10 ^ E.toNat := Nat.mul_le_mul_right _ hw
  · rw [show E.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    calc 10 ^ (-E).toNat * 2 ^ 1024 ≤ 10 ^ (-E).toNat * 10 ^ 310 := Nat.mul_le_mul_left _ p
      _ = 10 ^ ((-E).toNat + 310) := (Nat.pow_add _ _ _).symm
      _ ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ w := hw

theorem dec_tiny {w j : Nat} {E : Int} (hw0 : 0 < w) (hw : w < 10 ^ j) (h : E + j ≤ -324) :
    dec w E = some 0 := by
  unfold dec
  apply binary64Bits_tiny (Nat.mul_pos hw0 (ten_pos _)) (ten_pos _)
  have p : 2 * 2 ^ 1074 < 10 ^ 324 := by decide +kernel
  rw [show E.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
  calc 2 * (w * 2 ^ 1074) = w * (2 * 2 ^ 1074) := Nat.mul_left_comm _ _ _
    _ < 10 ^ j * 10 ^ 324 :=
        Nat.mul_lt_mul_of_lt_of_le hw (Nat.le_of_lt p) (Nat.pow_pos (by decide))
    _ = 10 ^ (j + 324) := (Nat.pow_add _ _ _).symm
    _ ≤ 10 ^ (-E).toNat := Nat.pow_le_pow_right (by decide) (by omega)

/-! ## No boundary strictly inside a 768-digit interval -/

theorem big_pow_fact : 2 ^ 54 * 5 ^ 1075 ≤ 10 ^ 767 * 10 := by decide +kernel

/-- A boundary `c · 2^(t-1)` is not strictly between `K / 10^M` and `(K + 1) / 10^M` when `K`
    has (at least) 768 digits: it is `c · 5^(1-t) · 10^(t-1)` with `c · 5^(1-t) < 10^768`. -/
theorem digit_gap {K M c : Nat} {t : Int} (hK : 10 ^ 767 ≤ K) (hc : c < 2 ^ 54)
    (ht : -1074 ≤ t)
    (h1 : 2 * K * 2 ^ (-t).toNat < c * 2 ^ t.toNat * 10 ^ M)
    (h2 : c * 2 ^ t.toNat * 10 ^ M < 2 * (K + 1) * 2 ^ (-t).toNat) : False := by
  by_cases hpos : 1 ≤ t
  · rw [show (-t).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h1 h2
    have e : c * 2 ^ t.toNat * 10 ^ M = 2 * (c * 2 ^ (t.toNat - 1) * 10 ^ M) := by
      rw [show t.toNat = t.toNat - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; ac_rfl
    rw [e] at h1 h2
    omega
  · have hV : (-t).toNat + 1 ≤ 1075 := by omega
    rw [show t.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h1 h2
    have e1 : 2 * K * 2 ^ (-t).toNat = K * 2 ^ ((-t).toNat + 1) := by rw [Nat.pow_succ]; ac_rfl
    have e2 : 2 * (K + 1) * 2 ^ (-t).toNat = (K + 1) * 2 ^ ((-t).toNat + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [e1] at h1
    rw [e2] at h2
    generalize (-t).toNat + 1 = V at h1 h2 hV
    have h5 : 0 < 5 ^ V := Nat.pow_pos (by decide)
    have ten : ∀ x, x * 2 ^ V * 5 ^ V = x * 10 ^ V := fun x => by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
    have g1 : K * 10 ^ V < c * 5 ^ V * 10 ^ M := by
      rw [← ten]
      calc K * 2 ^ V * 5 ^ V < c * 10 ^ M * 5 ^ V := Nat.mul_lt_mul_of_pos_right h1 h5
        _ = c * 5 ^ V * 10 ^ M := by ac_rfl
    have g2 : c * 5 ^ V * 10 ^ M < (K + 1) * 10 ^ V := by
      rw [← ten]
      calc c * 5 ^ V * 10 ^ M = c * 10 ^ M * 5 ^ V := by ac_rfl
        _ < (K + 1) * 2 ^ V * 5 ^ V := Nat.mul_lt_mul_of_pos_right h2 h5
    by_cases hVM : V ≤ M
    · have e : c * 5 ^ V * 10 ^ M = c * 5 ^ V * 10 ^ (M - V) * 10 ^ V := by
        rw [Nat.mul_assoc _ (10 ^ (M - V)), ← Nat.pow_add, Nat.sub_add_cancel hVM]
      rw [e] at g1 g2
      have := Nat.lt_of_mul_lt_mul_right g1
      have := Nat.lt_of_mul_lt_mul_right g2
      omega
    · have e : K * 10 ^ V = K * 10 ^ (V - M) * 10 ^ M := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [e] at g1
      have g3 := Nat.lt_of_mul_lt_mul_right g1
      have g4 : c * 5 ^ V < 10 ^ 767 * 10 :=
        calc c * 5 ^ V < 2 ^ 54 * 5 ^ 1075 :=
              Nat.mul_lt_mul_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hV)
                (Nat.pow_pos (by decide))
          _ ≤ 10 ^ 767 * 10 := big_pow_fact
      have g5 : 10 ^ 767 * 10 ≤ K * 10 ^ (V - M) :=
        Nat.mul_le_mul hK (by
          have := Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ V - M by omega)
          simpa using this)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans g3 g4) g5)

theorem noBoundary_dec {K g w1 w2 : Nat} {E : Int} (hK : 10 ^ 767 ≤ K) (hm : (g : Int) + E ≤ 0)
    (l1 : K * 10 ^ g < w1) (u1 : w1 < (K + 1) * 10 ^ g)
    (l2 : K * 10 ^ g < w2) (u2 : w2 < (K + 1) * 10 ^ g) :
    NoBoundary (w1 * 10 ^ E.toNat) (10 ^ (-E).toNat) (w2 * 10 ^ E.toNat) (10 ^ (-E).toNat) := by
  intro c t hc ht hA hB
  obtain ⟨M, hM⟩ : ∃ M : Nat, (-E).toNat = M + g := ⟨(-E).toNat - g, by omega⟩
  rw [show E.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one, hM, Nat.pow_add] at hA hB
  have d1 : 2 * K * 2 ^ (-t).toNat * 10 ^ g < c * 2 ^ t.toNat * 10 ^ M * 10 ^ g :=
    calc 2 * K * 2 ^ (-t).toNat * 10 ^ g = 2 * (K * 10 ^ g * 2 ^ (-t).toNat) := by ac_rfl
      _ < 2 * (w1 * 2 ^ (-t).toNat) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right l1 (Nat.two_pow_pos _))
            (by decide)
      _ ≤ c * (10 ^ M * 10 ^ g * 2 ^ t.toNat) := hA
      _ = c * 2 ^ t.toNat * 10 ^ M * 10 ^ g := by ac_rfl
  have d2 : c * 2 ^ t.toNat * 10 ^ M * 10 ^ g < 2 * (K + 1) * 2 ^ (-t).toNat * 10 ^ g :=
    calc c * 2 ^ t.toNat * 10 ^ M * 10 ^ g = c * (10 ^ M * 10 ^ g * 2 ^ t.toNat) := by ac_rfl
      _ ≤ 2 * (w2 * 2 ^ (-t).toNat) := hB
      _ < 2 * ((K + 1) * 10 ^ g * 2 ^ (-t).toNat) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right u2 (Nat.two_pow_pos _))
            (by decide)
      _ = 2 * (K + 1) * 2 ^ (-t).toNat * 10 ^ g := by ac_rfl
  exact digit_gap hK hc ht (Nat.lt_of_mul_lt_mul_right d1) (Nat.lt_of_mul_lt_mul_right d2)

/-- **Truncation is harmless**: two values strictly between `K · 10^(g+E)` and
    `(K + 1) · 10^(g+E)`, `K` of at least 768 digits, `g + E ≤ 0`, round alike. -/
theorem dec_between {K g w y : Nat} {E : Int} (hK : 10 ^ 767 ≤ K) (hm : (g : Int) + E ≤ 0)
    (l1 : K * 10 ^ g < w) (u1 : w < (K + 1) * 10 ^ g)
    (l2 : K * 10 ^ g < y) (u2 : y < (K + 1) * 10 ^ g) : dec w E = dec y E := by
  unfold dec
  have hw : 0 < w * 10 ^ E.toNat := Nat.mul_pos (by omega) (ten_pos _)
  have hy : 0 < y * 10 ^ E.toNat := Nat.mul_pos (by omega) (ten_pos _)
  rcases Nat.le_total w y with h | h
  · exact bits_eq_of_noBoundary hw (ten_pos _) hy (ten_pos _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) (noBoundary_dec hK hm l1 u1 l2 u2)
  · exact (bits_eq_of_noBoundary hy (ten_pos _) hw (ten_pos _)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) (noBoundary_dec hK hm l2 u2 l1 u1)).symm

/-! ## `bigRound` -/

/-- `bigRound`'s exponent of the leading bit. -/
def ebOf (N D : Nat) (e : Int) : Int :=
  let s : Int := (bitLength N : Int) - (bitLength D : Int)
  let below : Bool := if 0 ≤ s then N < D * 2 ^ s.toNat else N * 2 ^ (-s).toNat < D
  s + e - (if below then 1 else 0)

/-- `bigRound` after the leading bit's exponent. -/
def bigTail (N D : Nat) (e eb : Int) : Option Nat :=
  if 1023 < eb then none
  else if eb < -1075 then some 0
  else
    let exp2 : Int := if eb - 52 < -1074 then -1074 else eb - 52
    let k : Int := e - exp2
    let N' := N * 2 ^ k.toNat
    let D' := D * 2 ^ (-k).toNat
    let q0 := N' / D'
    let rem := N' % D'
    let q := if D' < 2 * rem ∨ (2 * rem = D' ∧ q0 % 2 = 1) then q0 + 1 else q0
    if 2 ^ 53 ≤ q then
      (if 2046 < exp2 + 1 + 1075 then none
       else some ((exp2 + 1 + 1075).toNat * 2 ^ 52))
    else if exp2 = -1074 ∧ q < 2 ^ 52 then some q
    else if 2046 < exp2 + 1075 then none
    else some (q % 2 ^ 52 + (exp2 + 1075).toNat * 2 ^ 52)

theorem bigRound_split (n : Nat) (e : Int) :
    bigRound n e = bigTail (n * 5 ^ e.toNat) (5 ^ (-e).toNat) e
      (ebOf (n * 5 ^ e.toNat) (5 ^ (-e).toNat) e) := rfl

theorem ebOf_eq (N D : Nat) (e : Int) : ebOf N D e = floorLog2 N D + e := by
  unfold ebOf floorLog2 atLeastTwoPow bitLength
  have hs : ((N.log2 + 1 : Nat) : Int) - ((D.log2 + 1 : Nat) : Int) =
      (N.log2 : Int) - D.log2 := by omega
  simp only [hs]
  generalize (N.log2 : Int) - D.log2 = l
  by_cases h : 0 ≤ l
  · by_cases h2 : N < D * 2 ^ l.toNat
    · have h3 : ¬ (N ≥ D * 2 ^ l.toNat) := by omega
      simp [h, h2, h3] <;> omega
    · have h3 : N ≥ D * 2 ^ l.toNat := by omega
      simp [h, h2, h3]
  · by_cases h2 : N * 2 ^ (-l).toNat < D
    · have h3 : ¬ (N * 2 ^ (-l).toNat ≥ D) := by omega
      simp [h, h2, h3] <;> omega
    · have h3 : N * 2 ^ (-l).toNat ≥ D := by omega
      simp [h, h2, h3]

/-- The packing of `bigRound` is the specification's `(k + 1074) · 2^52 + s`. -/
theorem pack_eq (k : Int) (s : Nat) (hk1 : -1074 ≤ k) (hk2 : k ≤ 971)
    (slo : k ≠ -1074 → 2 ^ 52 ≤ s) (shi : s ≤ 2 ^ 53) :
    (if 2 ^ 53 ≤ s then
      (if 2046 < k + 1 + 1075 then none
       else some ((k + 1 + 1075).toNat * 2 ^ 52))
    else if k = -1074 ∧ s < 2 ^ 52 then some s
    else if 2046 < k + 1075 then none
    else some (s % 2 ^ 52 + (k + 1075).toNat * 2 ^ 52)) =
    (if (k + 1074).toNat * 2 ^ 52 + s < 0x7ff * 2 ^ 52 then
      some ((k + 1074).toNat * 2 ^ 52 + s) else none) := by
  have p52 : (2 : Nat) ^ 52 = 4503599627370496 := rfl
  have p53 : (2 : Nat) ^ 53 = 9007199254740992 := rfl
  rw [p52, p53] at *
  by_cases c1 : 9007199254740992 ≤ s
  · rw [if_pos c1]
    by_cases c2 : 2046 < k + 1 + 1075
    · rw [if_pos c2, if_neg (by omega)]
    · rw [if_neg c2, if_pos (by omega)]
      exact congrArg some (by omega)
  · rw [if_neg c1]
    by_cases c2 : k = -1074 ∧ s < 4503599627370496
    · rw [if_pos c2, if_pos (by omega)]
      exact congrArg some (by omega)
    · rw [if_neg c2]
      by_cases c3 : 2046 < k + 1075
      · rw [if_pos c3, if_neg (by omega)]
      · rw [if_neg c3, if_pos (by omega)]
        exact congrArg some (by omega)

theorem bigTail_eq {N D : Nat} (hN : 0 < N) (hD : 0 < D) (e : Int) :
    bigTail N D e (floorLog2 N D + e) = binary64Bits (N * 2 ^ e.toNat) (D * 2 ^ (-e).toNat) := by
  have ha : 0 < N * 2 ^ e.toNat := Nat.mul_pos hN (Nat.two_pow_pos _)
  have hb : 0 < D * 2 ^ (-e).toNat := Nat.mul_pos hD (Nat.two_pow_pos _)
  have hf : floorLog2 (N * 2 ^ e.toNat) (D * 2 ^ (-e).toNat) = floorLog2 N D + e := by
    apply fl_unique ha hb
    · have := fl_lo hN hD
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      exact le_shift this (by omega)
    · have := fl_hi hN hD
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      exact lt_shift this (by omega)
  have L := fl_lo ha hb
  have U := fl_hi ha hb
  rw [hf] at L U
  generalize floorLog2 N D + e = f at *
  by_cases h1 : 1023 < f
  · have := le_shift L (p' := 1024) (r' := 0) (by omega)
    rw [Nat.pow_zero, Nat.mul_one] at this
    rw [binary64Bits_huge ha hb this]
    simp [bigTail, h1]
  by_cases h2 : f < -1075
  · have := lt_shift U (p' := 1074 + 1) (r' := 0) (by omega)
    rw [Nat.pow_zero, Nat.mul_one] at this
    rw [Nat.pow_succ] at this
    rw [binary64Bits_tiny ha hb (by
      calc 2 * (N * 2 ^ e.toNat * 2 ^ 1074) = N * 2 ^ e.toNat * (2 ^ 1074 * 2) := by
            rw [Nat.mul_comm (2 ^ 1074) 2, Nat.mul_left_comm]
        _ < D * 2 ^ (-e).toNat := this)]
    simp [bigTail, h1, h2]
  obtain ⟨k, hk⟩ : ∃ k, (if f - 52 < -1074 then (-1074 : Int) else f - 52) = k := ⟨_, rfl⟩
  have hkm : max (f - 52) (-1074) = k := by split at hk <;> omega
  -- the scaled pair of the model and of the specification
  have hA : N * 2 ^ e.toNat * 2 ^ (-k).toNat =
      N * 2 ^ (e - k).toNat * 2 ^ (e.toNat + (-k).toNat - (e - k).toNat) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have hB : D * 2 ^ (-e).toNat * 2 ^ k.toNat =
      D * 2 ^ (-(e - k)).toNat * 2 ^ (e.toNat + (-k).toNat - (e - k).toNat) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have hq : roundHalfEven (N * 2 ^ (e - k).toNat) (D * 2 ^ (-(e - k)).toNat) =
      roundHalfEven (N * 2 ^ e.toNat * 2 ^ (-k).toNat) (D * 2 ^ (-e).toNat * 2 ^ k.toNat) := by
    rw [hA, hB, rhe_mul _ _ _ (Nat.two_pow_pos _)]
  -- bounds on the rounded quotient
  have hBpos : 0 < D * 2 ^ (-e).toNat * 2 ^ k.toNat := Nat.mul_pos hb (Nat.two_pow_pos _)
  have hup : N * 2 ^ e.toNat * 2 ^ (-k).toNat < 2 ^ 53 * (D * 2 ^ (-e).toNat * 2 ^ k.toNat) := by
    have := lt_shift U (p' := (-k).toNat) (r' := k.toNat + 53) (by omega)
    rw [Nat.pow_add] at this
    calc N * 2 ^ e.toNat * 2 ^ (-k).toNat < D * 2 ^ (-e).toNat * (2 ^ k.toNat * 2 ^ 53) := this
      _ = 2 ^ 53 * (D * 2 ^ (-e).toNat * 2 ^ k.toNat) := by ac_rfl
  have slo : k ≠ -1074 → 2 ^ 52 ≤ roundHalfEven (N * 2 ^ e.toNat * 2 ^ (-k).toNat)
      (D * 2 ^ (-e).toNat * 2 ^ k.toNat) := fun hne => by
    have := le_shift L (p' := k.toNat + 52) (r' := (-k).toNat) (by omega)
    rw [Nat.pow_add] at this
    refine Nat.le_trans ?_ (div_le_rhe _ _)
    rw [Nat.le_div_iff_mul_le hBpos]
    calc 2 ^ 52 * (D * 2 ^ (-e).toNat * 2 ^ k.toNat) = D * 2 ^ (-e).toNat * (2 ^ k.toNat * 2 ^ 52) :=
          by ac_rfl
      _ ≤ N * 2 ^ e.toNat * 2 ^ (-k).toNat := this
  have shi : roundHalfEven (N * 2 ^ e.toNat * 2 ^ (-k).toNat)
      (D * 2 ^ (-e).toNat * 2 ^ k.toNat) ≤ 2 ^ 53 := by
    have h1 := rhe_le_succ (N * 2 ^ e.toNat * 2 ^ (-k).toNat) (D * 2 ^ (-e).toNat * 2 ^ k.toNat)
    have h2 : N * 2 ^ e.toNat * 2 ^ (-k).toNat / (D * 2 ^ (-e).toNat * 2 ^ k.toNat) < 2 ^ 53 :=
      (Nat.div_lt_iff_lt_mul hBpos).2 hup
    omega
  unfold bigTail binary64Bits
  simp only [h1, h2, if_false, hk, hf, hkm, q_eq_rhe, hq]
  generalize roundHalfEven (N * 2 ^ e.toNat * 2 ^ (-k).toNat)
      (D * 2 ^ (-e).toNat * 2 ^ k.toNat) = s at slo shi ⊢
  exact pack_eq k s (by omega) (by omega) slo shi

/-- **`bigRound` is the double nearest `n · 10^e`.** -/
theorem bigRound_eq_dec (n : Nat) (e : Int) (hn : 0 < n) : bigRound n e = dec n e := by
  have hN : 0 < n * 5 ^ e.toNat := Nat.mul_pos hn (Nat.pow_pos (by decide))
  have hD : 0 < 5 ^ (-e).toNat := Nat.pow_pos (by decide)
  rw [bigRound_split, ebOf_eq, bigTail_eq hN hD]
  unfold dec
  rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]

end SimdJson.Proofs.Fallback
