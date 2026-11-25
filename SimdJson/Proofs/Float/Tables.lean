import SimdJson.Model.Stage2Float

/-!
# Facts about the power-of-five table, checked by computation over `-342 ≤ q ≤ 308`
-/

namespace SimdJson.Proofs.Float

open SimdJson.Format SimdJson.Format.Stage2Tables

/-- `⌊217706 q / 2^16⌋`, the kernel's `⌊q · log₂ 10⌋`. -/
def fl (q : Int) : Int := Int.fdiv (q * 217706) 65536

/-- The facts checked for one `q`. -/
def tableOk (q : Int) : Bool :=
  let T := powerOfFive128 q
  decide (2 ^ 127 ≤ T) && decide (T < 2 ^ 128) &&
  (if 0 ≤ q then decide ((bitLength (5 ^ q.toNat) : Int) = fl q - q + 1)
   else decide ((bitLength (5 ^ (-q).toNat) : Int) = q - fl q)) &&
  (if 0 ≤ q ∧ q ≤ 23 then decide (T % 2 ^ 64 = 0) && decide (bitLength (5 ^ q.toNat) ≤ 128)
   else true)

theorem tableOk_all : (List.range 651).all (fun n => tableOk ((n : Int) - 342)) = true := by
  decide +kernel

theorem tableOk_of {q : Int} (h1 : -342 ≤ q) (h2 : q ≤ 308) : tableOk q = true := by
  have := List.all_eq_true.1 tableOk_all (q + 342).toNat (List.mem_range.2 (by omega))
  rwa [show ((q + 342).toNat : Int) - 342 = q by omega] at this

theorem table_range {q : Int} (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    2 ^ 127 ≤ powerOfFive128 q ∧ powerOfFive128 q < 2 ^ 128 := by
  have h := tableOk_of h1 h2
  unfold tableOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem bitLength_nonneg {q : Int} (h0 : 0 ≤ q) (h2 : q ≤ 308) :
    (bitLength (5 ^ q.toNat) : Int) = fl q - q + 1 := by
  have h := tableOk_of (q := q) (by omega) h2
  unfold tableOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, if_pos h0] at h
  exact h.1.2

theorem bitLength_neg {q : Int} (h1 : -342 ≤ q) (h0 : q < 0) :
    (bitLength (5 ^ (-q).toNat) : Int) = q - fl q := by
  have h := tableOk_of (q := q) h1 (by omega)
  unfold tableOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, if_neg (show ¬ 0 ≤ q by omega)] at h
  exact h.1.2

theorem table_small {q : Int} (h0 : 0 ≤ q) (h2 : q ≤ 23) :
    powerOfFive128 q % 2 ^ 64 = 0 ∧ bitLength (5 ^ q.toNat) ≤ 128 := by
  have h := tableOk_of (q := q) (by omega) (by omega)
  unfold tableOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, if_pos (show 0 ≤ q ∧ q ≤ 23 from ⟨h0, h2⟩)] at h
  exact h.2

/-! ## The exact value the table entry approximates

`powerOfFive128 q` approximates `tblN q / tblD q`: `5^q · 2^(128 - bitLength 5^q)` for `q ≥ 0`
(rounded down), `2^(bitLength 5^-q + 127) / 5^-q` for `q < 0` (rounded up). -/

/-- Numerator of the exact normalized power of five. -/
def tblN (q : Int) : Nat :=
  if 0 ≤ q then 5 ^ q.toNat * 2 ^ (128 - bitLength (5 ^ q.toNat))
  else 2 ^ (bitLength (5 ^ (-q).toNat) + 127)

/-- Denominator of the exact normalized power of five. -/
def tblD (q : Int) : Nat :=
  if 0 ≤ q then 2 ^ (bitLength (5 ^ q.toNat) - 128) else 5 ^ (-q).toNat

theorem tblD_pos (q : Int) : 0 < tblD q := by
  unfold tblD; split
  · exact Nat.two_pow_pos _
  · exact Nat.pow_pos (by decide)

theorem tbl_nonneg {q : Int} (hq : 0 ≤ q) :
    powerOfFive128 q * tblD q ≤ tblN q ∧ tblN q < (powerOfFive128 q + 1) * tblD q := by
  unfold powerOfFive128 tblN tblD
  simp only [if_pos hq]
  by_cases hbl : bitLength (5 ^ q.toNat) ≤ 128
  · rw [if_pos hbl, show bitLength (5 ^ q.toNat) - 128 = 0 by omega, Nat.pow_zero]
    omega
  · rw [if_neg hbl, show 128 - bitLength (5 ^ q.toNat) = 0 by omega, Nat.pow_zero, Nat.mul_one]
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add (Nat.two_pow_pos _)

theorem tbl_neg {q : Int} (hq : q < 0) :
    (powerOfFive128 q - 1) * tblD q ≤ tblN q ∧ tblN q < powerOfFive128 q * tblD q := by
  unfold powerOfFive128 tblN tblD
  simp only [if_neg (show ¬ 0 ≤ q by omega)]
  have hp : 0 < 5 ^ (-q).toNat := Nat.pow_pos (by decide)
  refine ⟨by rw [Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.lt_div_mul_add hp

theorem tbl_small {q : Int} (h0 : 0 ≤ q) (h2 : q ≤ 23) :
    tblD q = 1 ∧ tblN q = powerOfFive128 q := by
  have hs := (table_small h0 h2).2
  constructor
  · unfold tblD
    rw [if_pos h0, show bitLength (5 ^ q.toNat) - 128 = 0 by omega, Nat.pow_zero]
  · unfold powerOfFive128 tblN
    simp only [if_pos h0, if_pos hs]

end SimdJson.Proofs.Float
