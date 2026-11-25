import SimdJson.Proofs.PrintParse.Grammar
import SimdJson.Spec.Binary64

/-!
# A printed double reads back as itself

`decimalToBinary64_print`: for a finite double `bits`, the decimal `printDouble` writes rounds
back to `bits`, given `RoundingStatement` and `NearestUniqueStatement`.

The arithmetic: every finite double (sign bit clear) `m` has value `V m · 2^-1074` with `V` a
natural number strictly increasing in `m`; so `binary64Value` is injective on finite patterns, a
finite double is the unique nearest double to its own value, and that value is below
`overflowThreshold`. Large powers of two stay symbolic throughout.
-/

namespace SimdJson.Proofs.PrintParse

open SimdJson.Spec SimdJson.Format

/-- The value of the finite double `m`, in units of `2^-1074`. -/
def scaled (m : Nat) : Nat :=
  if m / 2 ^ 52 = 0 then m % 2 ^ 52 else (2 ^ 52 + m % 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1)

theorem two_ne_zero : (2 : Rat) ≠ 0 := by decide

theorem rat_two_pow (n : Nat) : (2 : Rat) ^ n = ((2 ^ n : Nat) : Rat) := by
  rw [Rat.natCast_pow]; rfl

theorem binary64Value_scaled (m : Nat) :
    binary64Value m = (scaled m : Rat) * (2 : Rat) ^ (-1074 : Int) := by
  simp only [binary64Value, scaled]
  by_cases he : m / 2 ^ 52 = 0
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]
    have hz : ((m / 2 ^ 52 : Nat) : Int) - 1075 = ((m / 2 ^ 52 - 1 : Nat) : Int) + (-1074) := by
      omega
    rw [hz, Rat.zpow_add two_ne_zero, Rat.zpow_natCast, Rat.natCast_mul, rat_two_pow,
      Rat.mul_assoc]

theorem scaled_step (m : Nat) (h : m + 1 < 0x7ff * 2 ^ 52) : scaled m < scaled (m + 1) := by
  unfold scaled
  by_cases hf : m % 2 ^ 52 + 1 < 2 ^ 52
  · have e1 : (m + 1) / 2 ^ 52 = m / 2 ^ 52 := by omega
    have e2 : (m + 1) % 2 ^ 52 = m % 2 ^ 52 + 1 := by omega
    rw [e1, e2]
    by_cases he : m / 2 ^ 52 = 0
    · rw [if_pos he, if_pos he]; omega
    · rw [if_neg he, if_neg he]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · have e1 : (m + 1) / 2 ^ 52 = m / 2 ^ 52 + 1 := by omega
    have e2 : (m + 1) % 2 ^ 52 = 0 := by omega
    have e3 : m % 2 ^ 52 = 2 ^ 52 - 1 := by omega
    rw [e1, e2, e3, if_neg (show ¬(m / 2 ^ 52 + 1 = 0) by omega), Nat.add_sub_cancel,
      Nat.add_zero]
    by_cases he : m / 2 ^ 52 = 0
    · rw [if_pos he, he, Nat.pow_zero]; omega
    · rw [if_neg he]
      obtain ⟨j, hj⟩ : ∃ j, m / 2 ^ 52 = j + 1 := ⟨m / 2 ^ 52 - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, Nat.pow_succ]
      have hP := Nat.two_pow_pos j
      show (2 ^ 52 + (2 ^ 52 - 1)) * 2 ^ j < (2 ^ 52 + 0) * (2 ^ j * 2)
      rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) hP

theorem scaled_lt (m d : Nat) (h : m + d + 1 < 0x7ff * 2 ^ 52) :
    scaled m < scaled (m + d + 1) := by
  induction d with
  | zero => exact scaled_step m (by omega)
  | succ d ih =>
    show scaled m < scaled (m + d + 1 + 1)
    exact Nat.lt_trans (ih (by omega)) (scaled_step _ (by omega))

theorem scaled_inj {a b : Nat} (ha : a < 0x7ff * 2 ^ 52) (hb : b < 0x7ff * 2 ^ 52)
    (h : scaled a = scaled b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := scaled_lt a (b - a - 1) (by omega)
    rw [show a + (b - a - 1) + 1 = b by omega] at this
    omega
  · exact hab
  · have := scaled_lt b (a - b - 1) (by omega)
    rw [show b + (a - b - 1) + 1 = a by omega] at this
    omega

theorem binary64Value_inj {a b : Nat} (ha : IsFiniteBits a) (hb : IsFiniteBits b)
    (h : binary64Value a = binary64Value b) : a = b := by
  rw [binary64Value_scaled, binary64Value_scaled] at h
  have hc : (2 : Rat) ^ (-1074 : Int) ≠ 0 := Rat.ne_of_gt (Rat.zpow_pos (by decide))
  have h' := congrArg (· / (2 : Rat) ^ (-1074 : Int)) h
  simp only [Rat.mul_div_cancel hc] at h'
  exact scaled_inj ha hb (Rat.natCast_inj.mp h')

/-- A finite double is the double nearest its own value. -/
theorem nearest_self (m : Nat) (hm : IsFiniteBits m) : IsNearestEven (binary64Value m) m := by
  refine ⟨hm, fun o ho hne => Or.inl ?_⟩
  rw [Rat.sub_self, Rat.abs_zero, Rat.abs_pos_iff]
  intro h0
  have : binary64Value m = binary64Value o := by
    have := congrArg (· + binary64Value o) h0
    simp only [Rat.sub_add_cancel, Rat.zero_add] at this
    exact this
  exact hne (binary64Value_inj ho hm this.symm)

theorem scaled_le (m : Nat) (hm : m < 0x7ff * 2 ^ 52) :
    scaled m + 2 * 2 ^ 2044 ≤ 2 ^ 54 * 2 ^ 2044 := by
  have h2045 : 2 ^ 2045 = 2 * 2 ^ 2044 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hP := Nat.two_pow_pos 2044
  unfold scaled
  by_cases he : m / 2 ^ 52 = 0
  · rw [if_pos he]
    generalize 2 ^ 2044 = P at *
    omega
  · rw [if_neg he]
    have h1 : (2 ^ 52 + m % 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1) ≤ (2 ^ 53 - 1) * 2 ^ 2045 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [h2045] at h1
    generalize (2 ^ 52 + m % 2 ^ 52) * 2 ^ (m / 2 ^ 52 - 1) = X at *
    generalize 2 ^ 2044 = P at *
    omega

/-- A finite double is below the overflow threshold. -/
theorem binary64Value_lt (m : Nat) (hm : IsFiniteBits m) :
    binary64Value m < overflowThreshold := by
  have hle := scaled_le m hm
  have hc : (0 : Rat) < (2 : Rat) ^ (-1074 : Int) := Rat.zpow_pos (by decide)
  have h970 : (2 : Rat) ^ (970 : Nat) = ((2 ^ 2044 : Nat) : Rat) * (2 : Rat) ^ (-1074 : Int) := by
    rw [← rat_two_pow, ← Rat.zpow_natCast, ← Rat.zpow_natCast, ← Rat.zpow_add two_ne_zero]
    rfl
  have h1024 : (2 : Rat) ^ (1024 : Nat) =
      ((2 ^ 54 : Nat) : Rat) * ((2 ^ 2044 : Nat) : Rat) * (2 : Rat) ^ (-1074 : Int) := by
    rw [← Rat.natCast_mul, ← Nat.pow_add, ← rat_two_pow, ← Rat.zpow_natCast,
      ← Rat.zpow_natCast, ← Rat.zpow_add two_ne_zero]
    rfl
  have hQ : (0 : Rat) < ((2 ^ 2044 : Nat) : Rat) := by
    have := Nat.two_pow_pos 2044
    exact Rat.natCast_lt_natCast.mpr this
  have hle' : ((scaled m : Nat) : Rat) + 2 * ((2 ^ 2044 : Nat) : Rat) ≤
      ((2 ^ 54 : Nat) : Rat) * ((2 ^ 2044 : Nat) : Rat) := by
    have := Rat.natCast_le_natCast.mpr hle
    simpa only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] using this
  rw [binary64Value_scaled, overflowThreshold, h970, h1024]
  generalize ((2 ^ 2044 : Nat) : Rat) = Q at *
  generalize ((2 ^ 54 : Nat) : Rat) = T at *
  generalize (2 : Rat) ^ (-1074 : Int) = c at *
  generalize ((scaled m : Nat) : Rat) = V at *
  have hlt : V < T * Q - Q := by grind
  have := Rat.mul_lt_mul_of_pos_right hlt hc
  grind

/-! ## The decimal `printDouble` writes -/

theorem zpow_of_nonneg (q : Rat) {k : Int} (hk : 0 ≤ k) : q ^ k = q ^ k.toNat := by
  rw [← Rat.zpow_natCast, Int.toNat_of_nonneg hk]

theorem decimal_print (s : Nat) (k : Int) :
    decimal (if 0 ≤ k then s * 2 ^ k.toNat else s * 5 ^ (-k).toNat) (if 0 ≤ k then 0 else k) =
      (s : Rat) * (2 : Rat) ^ k := by
  unfold decimal
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk, Rat.zpow_zero, Rat.mul_one, zpow_of_nonneg _ hk, Rat.natCast_mul,
      rat_two_pow]
  · rw [if_neg hk, if_neg hk]
    obtain ⟨n, hn⟩ : ∃ n : Nat, k = -(n : Int) := ⟨(-k).toNat, by omega⟩
    have hn' : (-k).toNat = n := by omega
    rw [hn', hn, Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast]
    have h10 : (10 : Rat) ^ n = (2 : Rat) ^ n * (5 : Rat) ^ n := by
      rw [rat_two_pow, show (10 : Rat) ^ n = ((10 ^ n : Nat) : Rat) by rw [Rat.natCast_pow]; rfl,
        show (5 : Rat) ^ n = ((5 ^ n : Nat) : Rat) by rw [Rat.natCast_pow]; rfl,
        ← Rat.natCast_mul, ← Nat.mul_pow]
    have h5 : (5 : Rat) ^ n ≠ 0 := Rat.ne_of_gt (Rat.pow_pos (by decide))
    rw [h10, Rat.natCast_mul, show ((5 ^ n : Nat) : Rat) = (5 : Rat) ^ n by
      rw [Rat.natCast_pow]; rfl]
    generalize (2 : Rat) ^ n = A at *
    generalize (5 : Rat) ^ n = B at *
    grind

theorem toNat_split (bits : UInt64) :
    dblE bits = bits.toNat % 2 ^ 63 / 2 ^ 52 ∧ dblF bits = bits.toNat % 2 ^ 63 % 2 ^ 52 := by
  have := bits.toNat_lt
  unfold dblE dblF
  constructor <;> omega

theorem binary64Value_print (bits : UInt64) :
    binary64Value (bits.toNat % 2 ^ 63) = (dblS bits : Rat) * (2 : Rat) ^ dblK bits := by
  obtain ⟨hE, hF⟩ := toNat_split bits
  simp only [binary64Value]
  rw [← hE, ← hF]
  unfold dblS dblK
  by_cases he : dblE bits = 0
  · rw [if_pos he, if_pos he, if_pos he]
  · rw [if_neg he, if_neg he, if_neg he]

theorem decimal_dbl (bits : UInt64) :
    decimal (dblMant bits) (dblExp bits) = binary64Value (bits.toNat % 2 ^ 63) := by
  rw [binary64Value_print, ← decimal_print]; rfl

/-- **A printed finite double reads back as itself.** -/
theorem decimalToBinary64_print (hRound : RoundingStatement) (hUnique : NearestUniqueStatement)
    (bits : UInt64) (hfin : bits.toNat % 2 ^ 63 < 0x7ff * 2 ^ 52) :
    decimalToBinary64 (dblSign bits) (dblMant bits) (dblExp bits) = some bits := by
  have hx := decimal_dbl bits
  have hn := nearest_self _ hfin
  have hb := binary64Value_lt _ hfin
  have hr := hRound (dblSign bits) (dblMant bits) (dblExp bits)
  cases hd : decimalToBinary64 (dblSign bits) (dblMant bits) (dblExp bits) with
  | none =>
    rw [hd] at hr
    have hr' : overflowThreshold ≤ decimal (dblMant bits) (dblExp bits) := hr
    rw [hx] at hr'
    exact absurd hr' (Rat.not_le.mpr hb)
  | some d =>
    rw [hd] at hr
    obtain ⟨_, hsign, hnear⟩ := hr
    rw [hx] at hnear
    have hm := hUnique _ _ _ hnear hn
    have h1 := bits.toNat_lt
    have h2 := d.toNat_lt
    congr 1
    apply UInt64.toNat_inj.mp
    unfold dblSign at hsign
    by_cases hs : bits.toNat / 2 ^ 63 = 1
    · simp only [hs, decide_true, if_true] at hsign; omega
    · simp [hs] at hsign; omega

end SimdJson.Proofs.PrintParse
