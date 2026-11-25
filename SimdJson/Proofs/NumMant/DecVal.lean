import SimdJson.Proofs.NumMant.Kernel
import SimdJson.Model.Stage2NumberScan

/-!
# Number mantissa: `digitRun` and `decVal`
-/

namespace SimdJson.Stage2.NumMant

open SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal)

theorem digitRun_le (rd : Nat → UInt8) (a n : Nat) : digitRun rd a n ≤ n := by
  induction n generalizing a with
  | zero => simp [digitRun]
  | succ n ih =>
    simp only [digitRun]
    split
    · have := ih (a + 1); omega
    · omega

theorem digitRun_digit (rd : Nat → UInt8) (a n : Nat) :
    ∀ j, j < digitRun rd a n → isDigit (rd (a + j)) = true := by
  induction n generalizing a with
  | zero => simp [digitRun]
  | succ n ih =>
    intro j hj
    simp only [digitRun] at hj
    split at hj
    · rename_i h
      cases j with
      | zero => simpa using h
      | succ j =>
        have := ih (a + 1) j (by omega)
        rwa [show a + 1 + j = a + (j + 1) by omega] at this
    · omega

theorem digitRun_stop (rd : Nat → UInt8) (a n : Nat) (h : digitRun rd a n < n) :
    isDigit (rd (a + digitRun rd a n)) = false := by
  induction n generalizing a with
  | zero => simp [digitRun] at h
  | succ n ih =>
    simp only [digitRun] at h ⊢
    split
    · rename_i hd
      rw [if_pos hd] at h
      have := ih (a + 1) (by omega)
      rwa [show a + 1 + digitRun rd (a + 1) n = a + (1 + digitRun rd (a + 1) n) by omega] at this
    · rename_i hd
      simpa using hd

/-- `digitRun` is determined by the digit test of the bytes. -/
theorem digitRun_eq_of (rd : Nat → UInt8) (a n k : Nat) (hk : k ≤ n)
    (hd : ∀ j, j < k → isDigit (rd (a + j)) = true)
    (hs : k < n → isDigit (rd (a + k)) = false) : digitRun rd a n = k := by
  induction n generalizing a k with
  | zero => simp [digitRun]; omega
  | succ n ih =>
    simp only [digitRun]
    cases k with
    | zero =>
      have := hs (by omega)
      simp only [Nat.add_zero] at this
      simp [this]
    | succ k =>
      have h0 := hd 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [if_pos h0, ih (a + 1) k (by omega)]
      · omega
      · intro j hj
        have := hd (j + 1) (by omega)
        rwa [show a + (j + 1) = a + 1 + j by omega] at this
      · intro hlt
        have := hs (by omega)
        rwa [show a + (k + 1) = a + 1 + k by omega] at this

theorem foldl_dec_init (g : Nat → Nat) (l : List Nat) (acc : Nat) :
    l.foldl (fun acc i => acc * 10 + g i) acc =
      acc * 10 ^ l.length + l.foldl (fun acc i => acc * 10 + g i) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (0 * 10 + g x), Nat.pow_succ]
    generalize 10 ^ l.length = P
    generalize List.foldl (fun acc i => acc * 10 + g i) 0 l = F
    have e : acc * (P * 10) = acc * 10 * P := by rw [Nat.mul_comm P 10, Nat.mul_assoc]
    rw [e, Nat.add_mul, Nat.zero_mul, Nat.zero_add]
    omega

/-- `decVal` of a concatenation. -/
theorem decVal_add (rd : Nat → UInt8) (a m n : Nat) :
    decVal rd a (m + n) = decVal rd a m * 10 ^ n + decVal rd (a + m) n := by
  unfold decVal
  rw [List.range_add, List.foldl_append, foldl_dec_init, List.length_map, List.length_range,
    List.foldl_map]
  simp only [Nat.add_assoc]

/-- Leading zeros do not change a decimal value. -/
theorem foldl_dec_zeros (g : Nat → Nat) (m n : Nat) (hz : ∀ i, i < m → g i = 0) :
    (List.range (m + n)).foldl (fun acc i => acc * 10 + g i) 0 =
      (List.range n).foldl (fun acc i => acc * 10 + g (m + i)) 0 := by
  rw [List.range_add, List.foldl_append, List.foldl_map]
  have h0 : (List.range m).foldl (fun acc i => acc * 10 + g i) 0 = 0 := by
    have : ∀ l : List Nat, (∀ i ∈ l, i < m) → l.foldl (fun acc i => acc * 10 + g i) 0 = 0 := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
        intro hl
        simp only [List.foldl_cons]
        rw [hz x (hl x (by simp))]
        exact ih (fun i hi => hl i (by simp [hi]))
    exact this _ (fun i hi => List.mem_range.mp hi)
  rw [h0]

/-- Sixteen numbers, as `dec8` halves. -/
theorem foldl_dec16 (g : Nat → Nat) :
    (List.range 16).foldl (fun acc i => acc * 10 + g i) 0 = dec8 g 0 * 10 ^ 8 + dec8 g 8 := by
  simp only [List.range, List.range.loop, List.foldl, dec8, Nat.reduceAdd]
  omega

end SimdJson.Stage2.NumMant
