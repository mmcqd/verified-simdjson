import SimdJson.Proofs.Big.ShlBit

/-!
# `.Lbig_shl`: the value after the bit shift
-/

namespace SimdJson.Stage2

open SimdJson.Proofs.Stage1Loop (u64Set)

theorem shl_or_toNat (x y : BitVec 64) (bs : Nat) (h1 : 1 ≤ bs) (h2 : bs < 64) :
    ((x <<< bs) ||| (y >>> (64 - bs))).toNat =
      x.toNat % 2 ^ (64 - bs) * 2 ^ bs + y.toNat / 2 ^ (64 - bs) := by
  have hQ : (2 : Nat) ^ 64 = 2 ^ bs * 2 ^ (64 - bs) := by rw [← Nat.pow_add]; congr 1; omega
  have hy := y.isLt
  have hlt : y.toNat / 2 ^ (64 - bs) < 2 ^ bs := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← hQ]; exact hy
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, hQ, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left, Nat.mul_comm (2 ^ bs),
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlt]

theorem shl_low_toNat (x : BitVec 64) (bs : Nat) (h2 : bs < 64) :
    (x <<< bs).toNat = x.toNat % 2 ^ (64 - bs) * 2 ^ bs := by
  have hQ : (2 : Nat) ^ 64 = 2 ^ bs * 2 ^ (64 - bs) := by rw [← Nat.pow_add]; congr 1; omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hQ, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left,
    Nat.mul_comm]

/-- The bits shifted out of word `n - 1` into word `n`. -/
def shlCarry (g : Nat → BitVec 64) (bs n : Nat) : Nat :=
  if n = 0 then 0 else (g (n - 1)).toNat / 2 ^ (64 - bs)

theorem shl_value (g : Nat → BitVec 64) (bs : Nat) (h1 : 1 ≤ bs) (h2 : bs < 64) :
    bigVal (u64Set (shlAbove g bs 0) 0 (shlWord g bs 0)) = bigVal g * 2 ^ bs % 2 ^ 2816 := by
  generalize hG : u64Set (shlAbove g bs 0) 0 (shlWord g bs 0) = G
  have hGj : ∀ j, (G j).toNat = (g j).toNat % 2 ^ (64 - bs) * 2 ^ bs + shlCarry g bs j := by
    intro j
    rw [← hG]
    by_cases hj : j = 0
    · subst hj; simp [u64Set, shlWord, shlCarry, shl_low_toNat _ _ h2]
    · simp only [u64Set, if_neg hj, shlAbove, if_pos (show 0 < j by omega), shlWord, shlCarry]
      exact shl_or_toNat _ _ _ h1 h2
  have hDE : (2 : Nat) ^ 64 = 2 ^ (64 - bs) * 2 ^ bs := by rw [← Nat.pow_add]; congr 1; omega
  have claim : ∀ n, bigValN G n + 2 ^ (64 * n) * shlCarry g bs n = bigValN g n * 2 ^ bs := by
    intro n
    induction n with
    | zero => simp [bigValN, shlCarry]
    | succ n ih =>
      rw [bigValN_succ, bigValN_succ, hGj n]
      have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
      have hc : shlCarry g bs (n + 1) = (g n).toNat / 2 ^ (64 - bs) := by simp [shlCarry]
      rw [e, hc, hDE]
      have hd := Nat.mod_add_div (g n).toNat (2 ^ (64 - bs))
      generalize 2 ^ (64 * n) = P at *
      generalize (g n).toNat = w at *
      generalize 2 ^ (64 - bs) = D at *
      generalize 2 ^ bs = E at *
      generalize shlCarry g bs n = C at *
      generalize bigValN G n = B at *
      generalize bigValN g n = A at *
      generalize w % D = r at *
      generalize w / D = q at *
      grind
  have h44 := claim 44
  have hB := bigVal_lt G
  unfold bigVal at hB ⊢
  rw [← h44]
  generalize bigValN G 44 = B at *
  generalize shlCarry g bs 44 = C
  rw [show 64 * 44 = 2816 by rfl] at *
  generalize (2 : Nat) ^ 2816 = Q at *
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]

end SimdJson.Stage2
