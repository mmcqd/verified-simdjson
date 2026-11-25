import SimdJson.Proofs.NumMant.DecVal

/-!
# Number mantissa: the 16 loaded bytes, their digit values and the nibble mask
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 eq_of_lane8_eq)

local macro "fin16_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
               k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
             rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
               subst h))

/-- The 16 bytes `rd d, …, rd (d + 15)` as `ldr q` loads them (two `pack64` halves). -/
def ldVec (rd : Nat → UInt8) (d : Nat) : BitVec 128 :=
  pack64 (rd (d + 8)).toBitVec (rd (d + 9)).toBitVec (rd (d + 10)).toBitVec
    (rd (d + 11)).toBitVec (rd (d + 12)).toBitVec (rd (d + 13)).toBitVec
    (rd (d + 14)).toBitVec (rd (d + 15)).toBitVec ++
  pack64 (rd d).toBitVec (rd (d + 1)).toBitVec (rd (d + 2)).toBitVec (rd (d + 3)).toBitVec
    (rd (d + 4)).toBitVec (rd (d + 5)).toBitVec (rd (d + 6)).toBitVec (rd (d + 7)).toBitVec

theorem lane8_ldVec (rd : Nat → UInt8) (d : Nat) (i : Fin 16) :
    lane8 (ldVec rd d) i = (rd (d + i.val)).toBitVec := by
  unfold ldVec pack64
  fin16_cases i <;> simp only [lane8, Nat.reduceMul, Nat.add_zero] <;> bv_decide

/-- `sub.16b v2, v0, v16`. -/
theorem lane8_digits (rd : Nat → UInt8) (d : Nat) (i : Fin 16) :
    lane8 (sub16 (ldVec rd d) (splat8 0x30#8)) i = (rd (d + i.val)).toBitVec - 0x30#8 := by
  rw [lane8_sub16, lane8_ldVec, SimdJson.Proofs.NeonSteps.lane8_splat8]

theorem foldr256_lt (g : Nat → Nat) (hg : ∀ i, g i < 256) (l : List Nat) :
    l.foldr (fun i acc => g i + 256 * acc) 0 < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
    have := hg x
    have : l.foldr (fun i acc => g i + 256 * acc) 0 + 1 ≤ 256 ^ l.length := ih
    have : 256 * (l.foldr (fun i acc => g i + 256 * acc) 0 + 1) ≤ 256 * 256 ^ l.length :=
      Nat.mul_le_mul_left _ this
    rw [Nat.mul_comm (256 ^ l.length)]
    omega

theorem foldr256_get (g : Nat → Nat) (hg : ∀ i, g i < 256) (l : List Nat) (k : Nat)
    (hk : k < l.length) :
    l.foldr (fun i acc => g i + 256 * acc) 0 / 256 ^ k % 256 = g l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x l ih =>
    simp only [List.foldr_cons]
    have := hg x
    cases k with
    | zero => simp; omega
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), ← Nat.div_div_eq_div_mul,
        show (g x + 256 * l.foldr (fun i acc => g i + 256 * acc) 0) / 256 =
          l.foldr (fun i acc => g i + 256 * acc) 0 by omega]
      exact ih k (by simp at hk; omega)

theorem n8_ofNat_digitLanes (rd : Nat → UInt8) (d : Nat) (i : Nat) (hi : i < 16) :
    n8 (BitVec.ofNat 128 (digitLanes rd d)) i = ((rd (d + i)).toNat + 208) % 256 := by
  have hg : ∀ j, ((rd (d + j)).toNat + 208) % 256 < 256 := fun j => Nat.mod_lt _ (by decide)
  have hlt := foldr256_lt (fun j => ((rd (d + j)).toNat + 208) % 256) hg (List.range 16)
  have hget := foldr256_get (fun j => ((rd (d + j)).toNat + 208) % 256) hg (List.range 16) i
    (by simp; omega)
  simp only [List.length_range, List.getElem_range] at hlt hget
  simp only [n8, BitVec.toNat_ofNat, digitLanes]
  generalize List.foldr (fun i acc => ((rd (d + i)).toNat + 208) % 256 + 256 * acc) 0
    (List.range 16) = X at hlt hget ⊢
  have e1 : (2 : Nat) ^ 128 = 256 ^ 16 := by decide
  have e2 : (2 : Nat) ^ (8 * i) = 256 ^ i := by rw [Nat.pow_mul]
  rw [e1, Nat.mod_eq_of_lt hlt, e2]
  exact hget

/-- `v2` holds `digitLanes rd d`. -/
theorem digits_eq (rd : Nat → UInt8) (d : Nat) :
    sub16 (ldVec rd d) (splat8 0x30#8) = BitVec.ofNat 128 (digitLanes rd d) := by
  apply eq_of_lane8_eq
  intro i
  apply BitVec.eq_of_toNat_eq
  rw [lane8_toNat (BitVec.ofNat 128 (digitLanes rd d)), n8_ofNat_digitLanes _ _ _ i.isLt,
    lane8_digits, BitVec.toNat_sub]
  simp only [UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  omega

end SimdJson.Stage2.NumMant
