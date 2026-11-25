import SimdJson.Proofs.NumMant.ChunkC

/-!
# Number mantissa, fraction paths: the nibble mask after the point

At label `4:` the code shifts the nibble mask of the 16 bytes at the first digit right by
`4 (il + 1)` bits (`lsr x15, x13, #4; lsl x13, x14, #2; lsr x15, x15, x13`): what is left is the
nibble mask of the `15 - il` bytes after the point. It is zero iff they are all digits, and
otherwise its trailing-zero count is `4 fl`.
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun nibbleMask)

/-- The nibble mask of the `n` bytes at `d` (nibble `i`: `0` for a digit, `15` otherwise). -/
def nibs (rd : Nat → UInt8) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if isDigit (rd d) then 0 else 15) + 16 * nibs rd (d + 1) n

theorem foldr_nibs (rd : Nat → UInt8) (n d : Nat) :
    (List.range n).foldr (fun i acc => (if isDigit (rd (d + i)) then 0 else 15) + 16 * acc) 0 =
      nibs rd d n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero, nibs, ← ih (d + 1)]
    congr 1
    congr 1
    congr 1
    funext i acc
    rw [show d + (i + 1) = d + 1 + i by omega]

theorem nibbleMask_nibs (rd : Nat → UInt8) (d : Nat) : nibbleMask rd d = nibs rd d 16 :=
  foldr_nibs rd 16 d

theorem nibs_add (rd : Nat → UInt8) (d a b : Nat) :
    nibs rd d (a + b) = nibs rd d a + 16 ^ a * nibs rd (d + a) b := by
  induction a generalizing d with
  | zero => simp [nibs]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, nibs, nibs, ih (d + 1),
      show d + 1 + a = d + (a + 1) by omega, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (16 ^ a) 16, Nat.mul_assoc]

theorem nibs_lt (rd : Nat → UInt8) (d n : Nat) : nibs rd d n < 16 ^ n := by
  induction n generalizing d with
  | zero => simp [nibs]
  | succ n ih =>
    have := ih (d + 1)
    rw [nibs, Nat.pow_succ]
    split <;> omega

theorem nibs_zero_iff (rd : Nat → UInt8) (d n : Nat) :
    nibs rd d n = 0 ↔ digitRun rd d n = n := by
  induction n generalizing d with
  | zero => simp [nibs, digitRun]
  | succ n ih =>
    rw [nibs, digitRun]
    split
    · rw [Nat.zero_add, Nat.mul_eq_zero, ih (d + 1)]; omega
    · simp

/-- Below the first non-digit, `4 K` zero bits, then a set bit. -/
theorem nibs_ctz (rd : Nat → UInt8) (d n : Nat) (h : digitRun rd d n < n) :
    nibs rd d n % 2 ^ (4 * digitRun rd d n) = 0 ∧
      (nibs rd d n).testBit (4 * digitRun rd d n) = true := by
  induction n generalizing d with
  | zero => simp [digitRun] at h
  | succ n ih =>
    rw [nibs, digitRun] at *
    split
    · rename_i hdg
      simp only [hdg, ite_true] at h
      have h' : digitRun rd (d + 1) n < n := by omega
      obtain ⟨h1, h2⟩ := ih (d + 1) h'
      rw [Nat.zero_add, show 4 * (1 + digitRun rd (d + 1) n) = 4 + 4 * digitRun rd (d + 1) n
        by omega, Nat.pow_add]
      refine ⟨?_, ?_⟩
      · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.mul_mod_mul_left, h1, Nat.mul_zero]
      · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_two_pow_mul]
        simp [h2]
    · rename_i hdg
      simp only [hdg, Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.pow_zero, Nat.mod_one,
        true_and, Nat.testBit_zero]
      simp only [decide_eq_true_eq]
      omega

/-- The mask shifted right by `4 (il + 1)` bits is the mask of the `15 - il` bytes after. -/
theorem nf_shift_val (rd : Nat → UInt8) (D il : Nat) (hil : il < 16) :
    (BitVec.ofNat 64 (nibbleMask rd D)).toNat / 2 ^ 4 / 2 ^ (4 * il) =
      nibs rd (D + il + 1) (15 - il) := by
  have hlt := nibs_lt rd D 16
  rw [nibbleMask_nibs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt),
    show (16 : Nat) = (il + 1) + (15 - il) by omega, nibs_add, Nat.div_div_eq_div_mul,
    ← Nat.pow_add, show 4 + 4 * il = 4 * (il + 1) by omega, Nat.pow_mul,
    show (2 : Nat) ^ 4 = 16 from rfl, show D + (il + 1) = D + il + 1 by omega]
  have := nibs_lt rd D (il + 1)
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt this, Nat.zero_add]

theorem nf_rbit_clz (rd : Nat → UInt8) (a n : Nat) (hn : n ≤ 16) (h : digitRun rd a n < n) :
    (BitVec.ofNat 64 (nibs rd a n)).reverse.clz = BitVec.ofNat 64 (4 * digitRun rd a n) := by
  rw [← reverseBits_eq_reverse, ← ofNat_countLeadingZeros64]
  obtain ⟨h1, h2⟩ := nibs_ctz rd a n h
  have hlt : nibs rd a n < 2 ^ 64 := by
    have := nibs_lt rd a n
    have h16 : 16 ^ n ≤ 16 ^ 16 := Nat.pow_le_pow_right (by decide) hn
    have : (16 : Nat) ^ 16 = 2 ^ 64 := by decide
    omega
  rw [clz_rbit _ (4 * digitRun rd a n) (by omega)]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [Nat.mod_eq_of_lt (a := 2 ^ (4 * digitRun rd a n) - 1)
      (by have := Nat.pow_lt_pow_right (a := 2) (by decide) (show 4 * digitRun rd a n < 64 by omega); omega),
      Nat.and_two_pow_sub_one_eq_mod, h1]
    rfl
  · rw [BitVec.getLsbD_ofNat]; simp [h2]; omega

end SimdJson.Stage2.NumFrac
