import SimdJson.Proofs.Rounding.Value
import SimdJson.Proofs.Float.Round

/-!
# What `binary64Bits a b` computes, over the rationals

With `X = a / b`, `k = max (⌊log₂ X⌋ - 52) (-1074)` (`kq`), `t = 2^k` and
`s = roundHalfEven (X / 2^k)` (`sig`):

* `|X - s·t| ≤ t / 2`, with equality only for even `s` (`round_core`);
* `X < 2^53 · t`, and `2^52 · t ≤ X` unless `k = -1074` (`range_core`);
* hence `s ≤ 2^53`, and `s ≥ 2^52` unless `k = -1074` (`sig_bounds`).

Nat facts come from `roundHalfEven` and from `Float/Round.lean`'s `floorLog2` lemmas; they are
moved to `Rat` once, through the identity `X · (b·2^k⁺) = (a·2^(-k)⁺) · 2^k` (`scale`) and the
sign-transfer lemmas `sgn_le`, `sgn_lt`, `sgn_eq`.
-/

namespace SimdJson.Proofs.Rounding

open SimdJson.Format

/-! ## Nat facts -/

theorem rhe_bounds (A B : Nat) (hB : 0 < B) :
    2 * roundHalfEven A B * B ≤ 2 * A + B ∧ 2 * A ≤ 2 * roundHalfEven A B * B + B ∧
    ((2 * A + B = 2 * roundHalfEven A B * B ∨ 2 * A = 2 * roundHalfEven A B * B + B) →
      roundHalfEven A B % 2 = 0) := by
  have hd := Nat.div_add_mod A B
  have hr := Nat.mod_lt A hB
  unfold roundHalfEven
  simp only [beq_iff_eq]
  generalize A / B = q at *
  generalize A % B = r at *
  have e1 : 2 * q * B = 2 * (B * q) := by rw [Nat.mul_comm B q, Nat.mul_assoc]
  have e2 : 2 * (q + 1) * B = 2 * (B * q) + 2 * B := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_comm q B, Nat.mul_add]
  split
  · rw [e1]; omega
  · split
    · rw [e2]; omega
    · split
      · rw [e1]; omega
      · rw [e2]; omega

theorem lt_chain {x y u w p q : Nat} (hx : x < 2 ^ u) (hy : 2 ^ w ≤ y) (h : u + p = w + q) :
    x * 2 ^ p < y * 2 ^ q :=
  calc x * 2 ^ p < 2 ^ u * 2 ^ p := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
    _ = 2 ^ w * 2 ^ q := by rw [← Nat.pow_add, ← Nat.pow_add, h]
    _ ≤ y * 2 ^ q := Nat.mul_le_mul_right _ hy

/-- `2^f ≤ a/b < 2^(f+1)` for `f = floorLog2 a b`, cross-multiplied. -/
theorem floor_nat {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    b * 2 ^ (floorLog2 a b).toNat ≤ a * 2 ^ (-(floorLog2 a b)).toNat ∧
    a * 2 ^ (-(floorLog2 a b + 1)).toNat < b * 2 ^ (floorLog2 a b + 1).toNat := by
  obtain ⟨ha1, ha2⟩ := SimdJson.Proofs.Float.log2_bounds ha
  obtain ⟨hb1, hb2⟩ := SimdJson.Proofs.Float.log2_bounds hb
  rcases SimdJson.Proofs.Float.floorLog2_cases a b with ⟨hc, hf⟩ | ⟨hc, hf⟩
  · rw [hf]
    rw [SimdJson.Proofs.Float.atLeastTwoPow_iff] at hc
    unfold SimdJson.Proofs.Float.sA SimdJson.Proofs.Float.sB at hc
    exact ⟨hc, lt_chain ha2 hb1 (by omega)⟩
  · rw [hf]
    have hc' : ¬ SimdJson.Proofs.Float.sB b ((a.log2 : Int) - b.log2) ≤
        SimdJson.Proofs.Float.sA a ((a.log2 : Int) - b.log2) := by
      rw [← SimdJson.Proofs.Float.atLeastTwoPow_iff, hc]; simp
    unfold SimdJson.Proofs.Float.sA SimdJson.Proofs.Float.sB at hc'
    refine ⟨Nat.le_of_lt (lt_chain hb2 ha1 (by omega)), ?_⟩
    rw [show (a.log2 : Int) - b.log2 - 1 + 1 = (a.log2 : Int) - b.log2 by omega]
    omega

/-! ## Moving to `Rat` -/

theorem scale (a : Nat) {b : Nat} (hb : 0 < b) (j : Int) :
    ((a : Rat) / b) * ((b * 2 ^ j.toNat : Nat) : Rat) =
      ((a * 2 ^ (-j).toNat : Nat) : Rat) * (2 : Rat) ^ j := by
  have hp : (2 : Rat) ^ j.toNat = (2 : Rat) ^ (-j).toNat * (2 : Rat) ^ j := by
    rw [← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add two_ne]
    congr 1; omega
  have hb' : (b : Rat) ≠ 0 := by
    rw [Ne, Rat.natCast_eq_zero_iff]; omega
  have hdiv : (a : Rat) / b * b = a := Rat.div_mul_cancel hb'
  rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow]
  simp only [Rat.natCast_ofNat] at *
  rw [hp]
  grind

theorem sgn_le {p q t B : Rat} (ht : 0 < t) (hB : 0 < B) (h : p * t = q * B) (hp : p ≤ 0) :
    q ≤ 0 := by
  have h1 : p * t ≤ 0 * t := Rat.mul_le_mul_of_nonneg_right hp (Rat.le_of_lt ht)
  have h2 : q * B ≤ 0 * B := by grind
  exact Rat.le_of_mul_le_mul_right h2 hB

theorem sgn_lt {p q t B : Rat} (ht : 0 < t) (hB : 0 < B) (h : p * t = q * B) (hp : p < 0) :
    q < 0 := by
  have h1 : p * t < 0 * t := Rat.mul_lt_mul_of_pos_right hp ht
  have h2 : q * B < 0 * B := by grind
  exact Rat.lt_of_mul_lt_mul_right h2 (Rat.le_of_lt hB)

theorem sgn_eq {p q t B : Rat} (ht : 0 < t) (hB : 0 < B) (h : p * t = q * B) (hq : q = 0) :
    p = 0 := by
  by_cases h1 : p < 0
  · have := sgn_lt ht hB h h1; grind
  · by_cases h2 : 0 < p
    · have := sgn_lt (p := -p) (q := -q) ht hB (by grind) (by grind); grind
    · grind

/-- `2^i ≤ 2^j` for `i ≤ j`. -/
theorem zpow_le_zpow {i j : Int} (h : i ≤ j) : (2 : Rat) ^ i ≤ (2 : Rat) ^ j := by
  have e : j = i + ((j - i).toNat : Int) := by omega
  rw [e, Rat.zpow_add two_ne, Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ (2 : Rat) ^ (j - i).toNat := by
    have h0 := Rat.natCast_le_natCast.2 (Nat.one_le_two_pow (n := (j - i).toNat))
    push_cast at h0
    exact h0
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (two_zpow_pos i))
  grind

theorem zpow_add_nat (k : Int) (n : Nat) : (2 : Rat) ^ (k + n) = (2 : Rat) ^ n * (2 : Rat) ^ k := by
  rw [Rat.zpow_add two_ne, Rat.zpow_natCast, Rat.mul_comm]

/-! ## The quantum, the significand and the bit pattern of `binary64Bits` -/

/-- The exponent of the quantum. -/
def kq (a b : Nat) : Int := max (floorLog2 a b - 52) (-1074)
/-- The integer significand. -/
def sig (a b : Nat) : Nat := roundHalfEven (a * 2 ^ (-(kq a b)).toNat) (b * 2 ^ (kq a b).toNat)
/-- The bit pattern before the overflow check. -/
def bitsOf (a b : Nat) : Nat := (kq a b + 1074).toNat * 2 ^ 52 + sig a b

theorem binary64Bits_def (a b : Nat) :
    binary64Bits a b = if bitsOf a b < 0x7ff * 2 ^ 52 then some (bitsOf a b) else none := rfl

theorem kq_ge (a b : Nat) : -1074 ≤ kq a b := by unfold kq; omega

/-- **Rounding to a multiple of `t = 2^k`.** -/
theorem round_core {a b : Nat} (hb : 0 < b) :
    2 * (sig a b : Rat) * (2 : Rat) ^ kq a b ≤ 2 * ((a : Rat) / b) + (2 : Rat) ^ kq a b ∧
    2 * ((a : Rat) / b) ≤ 2 * (sig a b : Rat) * (2 : Rat) ^ kq a b + (2 : Rat) ^ kq a b ∧
    ((2 * ((a : Rat) / b) + (2 : Rat) ^ kq a b = 2 * (sig a b : Rat) * (2 : Rat) ^ kq a b ∨
      2 * ((a : Rat) / b) = 2 * (sig a b : Rat) * (2 : Rat) ^ kq a b + (2 : Rat) ^ kq a b) →
      sig a b % 2 = 0) := by
  have hsc := scale a hb (kq a b)
  have hBpos : 0 < b * 2 ^ (kq a b).toNat := Nat.mul_pos hb (Nat.two_pow_pos _)
  obtain ⟨r1, r2, r3⟩ := rhe_bounds (a * 2 ^ (-(kq a b)).toNat) _ hBpos
  have ht := two_zpow_pos (kq a b)
  unfold sig
  generalize (2 : Rat) ^ kq a b = t at *
  generalize roundHalfEven (a * 2 ^ (-(kq a b)).toNat) (b * 2 ^ (kq a b).toNat) = s at *
  generalize a * 2 ^ (-(kq a b)).toNat = A at *
  generalize b * 2 ^ (kq a b).toNat = B at *
  generalize (a : Rat) / b = X at *
  have hB : (0 : Rat) < B := Rat.natCast_pos.2 hBpos
  have r1' : ((2 * s * B : Nat) : Rat) ≤ ((2 * A + B : Nat) : Rat) := Rat.natCast_le_natCast.2 r1
  have r2' : ((2 * A : Nat) : Rat) ≤ ((2 * s * B + B : Nat) : Rat) := Rat.natCast_le_natCast.2 r2
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at r1' r2'
  refine ⟨?_, ?_, ?_⟩
  · have := sgn_le (p := 2 * s * B - (2 * A + B)) (q := 2 * s * t - (2 * X + t)) ht hB
      (by grind) (by grind)
    grind
  · have := sgn_le (p := 2 * A - (2 * s * B + B)) (q := 2 * X - (2 * s * t + t)) ht hB
      (by grind) (by grind)
    grind
  · intro h
    apply r3
    rcases h with h | h
    · left
      have := sgn_eq (p := 2 * A + B - 2 * s * B) (q := 2 * X + t - 2 * s * t) ht hB
        (by grind) (by grind)
      have e : ((2 * A + B : Nat) : Rat) = ((2 * s * B : Nat) : Rat) := by
        simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]; grind
      exact Rat.natCast_inj.1 e
    · right
      have := sgn_eq (p := 2 * A - (2 * s * B + B)) (q := 2 * X - (2 * s * t + t)) ht hB
        (by grind) (by grind)
      have e : ((2 * A : Nat) : Rat) = ((2 * s * B + B : Nat) : Rat) := by
        simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]; grind
      exact Rat.natCast_inj.1 e

/-- `2^f ≤ a/b < 2^(f+1)` for `f = floorLog2 a b`. -/
theorem floor_rat {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (2 : Rat) ^ floorLog2 a b ≤ (a : Rat) / b ∧ (a : Rat) / b < (2 : Rat) ^ (floorLog2 a b + 1) := by
  obtain ⟨h1, h2⟩ := floor_nat ha hb
  have s1 := scale a hb (floorLog2 a b)
  have s2 := scale a hb (floorLog2 a b + 1)
  have t1 := two_zpow_pos (floorLog2 a b)
  have t2 := two_zpow_pos (floorLog2 a b + 1)
  have B1 : (0 : Rat) < ((b * 2 ^ (floorLog2 a b).toNat : Nat) : Rat) :=
    Rat.natCast_pos.2 (Nat.mul_pos hb (Nat.two_pow_pos _))
  have B2 : (0 : Rat) < ((b * 2 ^ (floorLog2 a b + 1).toNat : Nat) : Rat) :=
    Rat.natCast_pos.2 (Nat.mul_pos hb (Nat.two_pow_pos _))
  have h1' := Rat.natCast_le_natCast.2 h1
  have h2' := Rat.natCast_lt_natCast.2 h2
  generalize ((b * 2 ^ (floorLog2 a b).toNat : Nat) : Rat) = B at *
  generalize ((b * 2 ^ (floorLog2 a b + 1).toNat : Nat) : Rat) = B' at *
  generalize ((a * 2 ^ (-(floorLog2 a b)).toNat : Nat) : Rat) = A at *
  generalize ((a * 2 ^ (-(floorLog2 a b + 1)).toNat : Nat) : Rat) = A' at *
  generalize (2 : Rat) ^ (floorLog2 a b) = T at *
  generalize (2 : Rat) ^ (floorLog2 a b + 1) = T' at *
  generalize (a : Rat) / b = X at *
  constructor
  · have := sgn_le (p := B - A) (q := T - X) t1 B1 (by grind) (by grind)
    grind
  · have := sgn_lt (p := A' - B') (q := X - T') t2 B2 (by grind) (by grind)
    grind

/-- **The range of the value relative to the quantum.** -/
theorem range_core {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (a : Rat) / b < (2 : Rat) ^ (53 : Nat) * (2 : Rat) ^ kq a b ∧
    (kq a b ≠ -1074 → (2 : Rat) ^ (52 : Nat) * (2 : Rat) ^ kq a b ≤ (a : Rat) / b) := by
  obtain ⟨f1, f2⟩ := floor_rat ha hb
  constructor
  · rw [← zpow_add_nat]
    have := zpow_le_zpow (i := floorLog2 a b + 1) (j := kq a b + ((53 : Nat) : Int))
      (by unfold kq; omega)
    grind
  · intro hk
    rw [← zpow_add_nat, show kq a b + ((52 : Nat) : Int) = floorLog2 a b by unfold kq at *; omega]
    exact f1

theorem sig_bounds {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    sig a b ≤ 2 ^ 53 ∧ (2 ^ 52 ≤ sig a b ∨ kq a b = -1074) := by
  obtain ⟨r1, r2, -⟩ := round_core (a := a) hb
  obtain ⟨g1, g2⟩ := range_core ha hb
  have ht := two_zpow_pos (kq a b)
  generalize (2 : Rat) ^ kq a b = t at *
  generalize (a : Rat) / b = X at *
  constructor
  · have h : (2 * (sig a b : Rat)) * t < ((2 ^ 54 + 1 : Nat) : Rat) * t := by
      simp only [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat] at *
      grind
    have h' := Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt ht)
    have : ((2 * sig a b : Nat) : Rat) < ((2 ^ 54 + 1 : Nat) : Rat) := by
      rw [Rat.natCast_mul]; exact h'
    have := Rat.natCast_lt_natCast.1 this
    omega
  · by_cases hk : kq a b = -1074
    · exact Or.inr hk
    · left
      have g2 := g2 hk
      have h : ((2 ^ 53 - 1 : Nat) : Rat) * t ≤ (2 * (sig a b : Rat)) * t := by
        rw [show (2 ^ 53 - 1 : Nat) = 9007199254740991 from rfl, Rat.natCast_ofNat]
        grind
      have h' := Rat.le_of_mul_le_mul_right h ht
      have : ((2 ^ 53 - 1 : Nat) : Rat) ≤ ((2 * sig a b : Nat) : Rat) := by
        rw [Rat.natCast_mul]; exact h'
      have := Rat.natCast_le_natCast.1 this
      omega

end SimdJson.Proofs.Rounding
