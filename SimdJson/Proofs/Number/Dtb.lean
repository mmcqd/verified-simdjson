import SimdJson.Model.Stage2Number

/-!
# Facts about `decimalToBinary64`

* the sign is ORed in after the magnitude is rounded (`dtb_eq_nearestBits`);
* the rounding depends only on the value: `m · 10^z` at exponent `e` rounds like `m` at `e + z`
  (`nearestBits_scale`), because `binary64Bits a b` only depends on the rational `a / b`.
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem binary64Bits_lt {a b r : Nat} (h : binary64Bits a b = some r) : r < 0x7ff * 2 ^ 52 := by
  unfold binary64Bits at h
  simp only at h
  split at h
  · cases h; assumption
  · cases h

/-- `atLeastTwoPow` with the exponent written as a difference of naturals. -/
theorem atLeastTwoPow_sub (a b X Y : Nat) :
    atLeastTwoPow a b ((Y : Int) - X) = decide (b * 2 ^ Y ≤ a * 2 ^ X) := by
  unfold atLeastTwoPow
  by_cases hXY : X ≤ Y
  · have h0 : (0 : Int) ≤ (Y : Int) - X := by omega
    have ht : ((Y : Int) - X).toNat = Y - X := by omega
    simp only [h0, ite_true, ht, ge_iff_le]
    have hY : 2 ^ Y = 2 ^ (Y - X) * 2 ^ X := by rw [← Nat.pow_add]; congr 1; omega
    rw [hY, ← Nat.mul_assoc]
    exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff (Nat.two_pow_pos X)).symm
  · have h0 : ¬ (0 : Int) ≤ (Y : Int) - X := by omega
    have ht : (-((Y : Int) - X)).toNat = X - Y := by omega
    simp only [h0, ite_false, ht, ge_iff_le]
    have hX : 2 ^ X = 2 ^ (X - Y) * 2 ^ Y := by rw [← Nat.pow_add]; congr 1; omega
    rw [hX, ← Nat.mul_assoc]
    exact decide_eq_decide.mpr (Nat.mul_le_mul_right_iff (Nat.two_pow_pos Y)).symm

/-- Every integer is a difference of naturals. -/
theorem int_sub_nat (l : Int) : ∃ X Y : Nat, l = (Y : Int) - X :=
  ⟨l.natAbs - l.toNat, l.toNat, by omega⟩

theorem atLeastTwoPow_scale (a b c : Nat) (hc : 0 < c) (l : Int) :
    atLeastTwoPow (a * c) (b * c) l = atLeastTwoPow a b l := by
  obtain ⟨X, Y, rfl⟩ := int_sub_nat l
  rw [atLeastTwoPow_sub, atLeastTwoPow_sub]
  congr 1
  apply propext
  rw [Nat.mul_right_comm b, Nat.mul_right_comm a, Nat.mul_le_mul_right_iff hc]

theorem atLeastTwoPow_anti (a b : Nat) {l l' : Int} (hl : l ≤ l')
    (h : atLeastTwoPow a b l' = true) : atLeastTwoPow a b l = true := by
  obtain ⟨X, Y, rfl⟩ := int_sub_nat l'
  obtain ⟨X', Y', hl'⟩ : ∃ X' Y' : Nat, l = (Y' : Int) - X' ∧ Y' + X ≤ Y + X' := by
    refine ⟨l.natAbs - l.toNat + X + Y, l.toNat + X + Y, by omega, by omega⟩
  obtain ⟨rfl, hle⟩ := hl'
  rw [atLeastTwoPow_sub] at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  -- b 2^Y' 2^X ≤ b 2^Y 2^X' ≤ a 2^X 2^X'
  have h1 : b * 2 ^ Y' * 2 ^ X ≤ a * 2 ^ X' * 2 ^ X := by
    calc b * 2 ^ Y' * 2 ^ X = b * 2 ^ (Y' + X) := by rw [Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ b * 2 ^ (Y + X') := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hle)
      _ = b * 2 ^ Y * 2 ^ X' := by rw [Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ a * 2 ^ X * 2 ^ X' := Nat.mul_le_mul_right _ h
      _ = a * 2 ^ X' * 2 ^ X := by rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right_iff (Nat.two_pow_pos X)).mp h1

/-- `floorLog2 a b` is the `L` with `2^L ≤ a / b < 2^(L+1)`. -/
theorem floorLog2_spec (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    atLeastTwoPow a b (floorLog2 a b) = true ∧ atLeastTwoPow a b (floorLog2 a b + 1) = false := by
  have ha1 := Nat.log2_self_le (Nat.ne_of_gt ha)
  have ha2 := Nat.lt_log2_self (n := a)
  have hb1 := Nat.log2_self_le (Nat.ne_of_gt hb)
  have hb2 := Nat.lt_log2_self (n := b)
  have lo : atLeastTwoPow a b ((Nat.log2 a : Int) - (Nat.log2 b : Int) - 1) = true := by
    have : ((Nat.log2 a : Int) - (Nat.log2 b : Int) - 1) =
        ((Nat.log2 a : Nat) : Int) - ((Nat.log2 b + 1 : Nat) : Int) := by omega
    rw [this, atLeastTwoPow_sub]
    simp only [decide_eq_true_eq]
    calc b * 2 ^ a.log2 ≤ 2 ^ (b.log2 + 1) * 2 ^ a.log2 := Nat.mul_le_mul_right _ (Nat.le_of_lt hb2)
      _ ≤ 2 ^ (b.log2 + 1) * a := Nat.mul_le_mul_left _ ha1
      _ = a * 2 ^ (b.log2 + 1) := Nat.mul_comm _ _
  have hi : atLeastTwoPow a b ((Nat.log2 a : Int) - (Nat.log2 b : Int) + 1) = false := by
    have : ((Nat.log2 a : Int) - (Nat.log2 b : Int) + 1) =
        ((Nat.log2 a + 1 : Nat) : Int) - ((Nat.log2 b : Nat) : Int) := by omega
    rw [this, atLeastTwoPow_sub]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    calc a * 2 ^ b.log2 < 2 ^ (a.log2 + 1) * 2 ^ b.log2 :=
          Nat.mul_lt_mul_of_pos_right ha2 (Nat.two_pow_pos _)
      _ ≤ 2 ^ (a.log2 + 1) * b := Nat.mul_le_mul_left _ hb1
      _ = b * 2 ^ (a.log2 + 1) := Nat.mul_comm _ _
  unfold floorLog2
  simp only
  split
  · rename_i h; exact ⟨h, hi⟩
  · rename_i h
    refine ⟨lo, ?_⟩
    have : (Nat.log2 a : Int) - (Nat.log2 b : Int) - 1 + 1 = (Nat.log2 a : Int) - (Nat.log2 b : Int) := by
      omega
    rw [this]; simpa using h

theorem floorLog2_unique (a b : Nat) {L L' : Int}
    (h : atLeastTwoPow a b L = true ∧ atLeastTwoPow a b (L + 1) = false)
    (h' : atLeastTwoPow a b L' = true ∧ atLeastTwoPow a b (L' + 1) = false) : L = L' := by
  rcases Int.lt_trichotomy L L' with hl | hl | hl
  · have := atLeastTwoPow_anti a b (show L + 1 ≤ L' by omega) h'.1
    rw [h.2] at this; cases this
  · exact hl
  · have := atLeastTwoPow_anti a b (show L' + 1 ≤ L by omega) h.1
    rw [h'.2] at this; cases this

theorem floorLog2_scale (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    floorLog2 (a * c) (b * c) = floorLog2 a b := by
  have h1 := floorLog2_spec (a * c) (b * c) (Nat.mul_pos ha hc) (Nat.mul_pos hb hc)
  rw [atLeastTwoPow_scale a b c hc, atLeastTwoPow_scale a b c hc] at h1
  exact floorLog2_unique a b h1 (floorLog2_spec a b ha hb)

theorem roundHalfEven_scale (x y c : Nat) (hc : 0 < c) :
    roundHalfEven (x * c) (y * c) = roundHalfEven x y := by
  unfold roundHalfEven
  simp only
  rw [Nat.mul_div_mul_right _ _ hc, Nat.mul_mod_mul_right]
  have e1 : (2 * (x % y * c) < y * c) = (2 * (x % y) < y) := by
    apply propext; rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hc
  have e2 : (2 * (x % y * c) > y * c) = (2 * (x % y) > y) := by
    apply propext; rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_right hc
  simp only [e1, e2]

/-- `binary64Bits` depends only on the rational `a / b`. -/
theorem binary64Bits_scale (a b c : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    binary64Bits (a * c) (b * c) = binary64Bits a b := by
  unfold binary64Bits
  simp only
  rw [floorLog2_scale a b c ha hb hc]
  rw [Nat.mul_right_comm a c, Nat.mul_right_comm b c, roundHalfEven_scale _ _ _ hc]

/-- The sign is applied after rounding the magnitude. -/
theorem dtb_eq_nearestBits (neg : Bool) (m : Nat) (e : Int) :
    decimalToBinary64 neg m e =
      if m = 0 then some (UInt64.ofNat (signBit neg))
      else (nearestBits m e).map (fun b => UInt64.ofNat (signBit neg + b)) := by
  unfold nearestBits decimalToBinary64 signBit
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, beq_iff_eq, ite_false, Option.map_map]
    cases h : binary64Bits (m * 10 ^ e.toNat) (10 ^ (-e).toNat) with
    | none => rfl
    | some r =>
      have := binary64Bits_lt h
      simp only [Option.map_some, Function.comp, Nat.zero_add, Bool.false_eq_true, ite_false]
      rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]

theorem binary64Bits_scale10 (m z : Nat) (e : Int) (hm : 0 < m) :
    binary64Bits (m * 10 ^ z * 10 ^ e.toNat) (10 ^ (-e).toNat) =
      binary64Bits (m * 10 ^ (e + z).toNat) (10 ^ (-(e + z)).toNat) := by
  have hp : ∀ k, 0 < 10 ^ k := fun k => Nat.pow_pos (by decide)
  by_cases he : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    have h1 : ((k : Int) + z).toNat = z + k := by omega
    have h2 : (-((k : Int) + z)).toNat = 0 := by omega
    have h3 : (-(k : Int)).toNat = 0 := by omega
    rw [Int.toNat_natCast, h1, h2, h3, Nat.pow_add, Nat.mul_assoc]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    by_cases hkz : k ≤ z
    · have h1 : (-(k : Int) + z).toNat = z - k := by omega
      have h2 : (-(-(k : Int) + z)).toNat = 0 := by omega
      have h3 : (-(k : Int)).toNat = 0 := by omega
      have h4 : (-(-(k : Int))).toNat = k := by omega
      rw [h1, h2, h3, h4, Nat.pow_zero, Nat.mul_one]
      have : m * 10 ^ z = m * 10 ^ (z - k) * 10 ^ k := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [this]
      have := binary64Bits_scale (m * 10 ^ (z - k)) 1 (10 ^ k) (Nat.mul_pos hm (hp _)) (by decide) (hp _)
      rw [Nat.one_mul] at this
      exact this
    · have h1 : (-(k : Int) + z).toNat = 0 := by omega
      have h2 : (-(-(k : Int) + z)).toNat = k - z := by omega
      have h3 : (-(k : Int)).toNat = 0 := by omega
      have h4 : (-(-(k : Int))).toNat = k := by omega
      rw [h1, h2, h3, h4, Nat.pow_zero, Nat.mul_one]
      have : 10 ^ k = 10 ^ (k - z) * 10 ^ z := by rw [← Nat.pow_add]; congr 1; omega
      rw [this, binary64Bits_scale _ _ _ hm (hp _) (hp _), Nat.mul_one]

theorem nearestBits_scale (m z : Nat) (e : Int) (hm : 0 < m) :
    nearestBits (m * 10 ^ z) e = nearestBits m (e + z) := by
  unfold nearestBits decimalToBinary64
  have hpos : 0 < m * 10 ^ z := Nat.mul_pos hm (Nat.pow_pos (by decide))
  have hm' : (m * 10 ^ z == 0) = false := by simp; omega
  have hm'' : (m == 0) = false := by simp; omega
  simp only [hm', hm'', Bool.false_eq_true, ite_false]
  rw [binary64Bits_scale10 m z e hm]

end SimdJson.Proofs.Number
