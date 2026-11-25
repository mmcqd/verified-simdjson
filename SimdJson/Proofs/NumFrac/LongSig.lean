import SimdJson.Proofs.NumFrac.LongHi

/-!
# Number mantissa, long fraction path: the 19 slots give the whole mantissa
-/

namespace SimdJson.Stage2.NumFrac

open SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (decVal digitVal)

theorem nf_decVal_zero (rd : Nat → UInt8) (a : Nat) : decVal rd a 0 = 0 := rfl

theorem nf_decVal_succ (rd : Nat → UInt8) (a n : Nat) :
    decVal rd a (n + 1) = decVal rd a n * 10 + digitVal (rd (a + n)) := by
  rw [decVal_add]
  simp [decVal]

theorem nf_long_sig (rd : Nat → UInt8) (D il e : Nat) (he1 : 16 ≤ e) (he2 : e ≤ 21)
    (h0 : e = 21 → digitVal (skipRd rd D il 0) = 0) :
    (nfHb rd D il e 2 + 10 * nfHb rd D il e 1 + 100 * nfHb rd D il e 0) * 10000000000000000 +
      decVal (skipRd rd D il) (e - 1 - min 16 (e - 1)) (min 16 (e - 1)) =
      decVal (skipRd rd D il) 0 (e - 1) := by
  unfold nfHb
  have hc : e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 ∨ e = 21 := by omega
  rcases hc with h | h | h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [Nat.min_def, ite_true, ite_false, Nat.reduceAdd, Nat.reduceSub]
  · simp
  · simp
  · rw [show (17 : Nat) = 1 + 16 from rfl, decVal_add, nf_decVal_succ (skipRd rd D il) 0 0, nf_decVal_zero]
    simp
  · rw [show (18 : Nat) = 2 + 16 from rfl, decVal_add, nf_decVal_succ (skipRd rd D il) 0 1, nf_decVal_succ (skipRd rd D il) 0 0, nf_decVal_zero]
    simp; omega
  · rw [show (19 : Nat) = 3 + 16 from rfl, decVal_add, nf_decVal_succ (skipRd rd D il) 0 2, nf_decVal_succ (skipRd rd D il) 0 1, nf_decVal_succ (skipRd rd D il) 0 0, nf_decVal_zero]
    simp; omega
  · have h00 := h0 rfl
    rw [show (20 : Nat) = 4 + 16 from rfl, decVal_add, nf_decVal_succ (skipRd rd D il) 0 3, nf_decVal_succ (skipRd rd D il) 0 2, nf_decVal_succ (skipRd rd D il) 0 1, nf_decVal_succ (skipRd rd D il) 0 0, nf_decVal_zero]
    simp only [Nat.zero_add] at h00 ⊢
    rw [h00]
    simp; omega

end SimdJson.Stage2.NumFrac
