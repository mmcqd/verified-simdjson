import SimdJson.Exe.Interface
import SimdJson.Exe.FileContents.Elf

/-!
# Gluing chunk-by-chunk byte comparisons

The kernel cannot compare lists of thousands of bytes in one `decide` (its recursion is as
deep as the list). `fc_prefixb` tests that one byte list starts another; `fc_glue` assembles an equality
`A.take R.length = R` from comparisons of `c`-byte chunks, each checked separately.
-/

namespace SimdJson.Exe.FileContents

/-- `fc_prefixb a r`: the byte list `r` is a prefix of `a` (compared by value). -/
def fc_prefixb : List (BitVec 8) → List (BitVec 8) → Bool
  | _, [] => true
  | a :: as, b :: bs => a.toNat.beq b.toNat && fc_prefixb as bs
  | [], _ :: _ => false

theorem fc_prefixb_sound : ∀ (a r : List (BitVec 8)), fc_prefixb a r = true → a.take r.length = r
  | _, [], _ => by simp
  | a :: as, b :: bs, h => by
    simp only [fc_prefixb, Bool.and_eq_true] at h
    simp only [List.length_cons, List.take_succ_cons]
    rw [BitVec.toNat_inj.mp (Nat.eq_of_beq_eq_true h.1), fc_prefixb_sound as bs h.2]
  | [], _ :: _, h => by simp [fc_prefixb] at h

/-- `A` starts with `R`, given that every `c`-byte chunk of `R` is where it should be in `A`. -/
theorem fc_glue {A R : List (BitVec 8)} (c n : Nat) (hc : 0 < c) (hR : R.length ≤ c * n)
    (h : ∀ i, i < n → fc_prefixb (A.drop (c * i)) ((R.drop (c * i)).take c) = true) :
    A.take R.length = R := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  split
  · rename_i hj
    have hi : j / c < n := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [Nat.mul_comm]; omega)
    have hr : j % c < c := Nat.mod_lt _ hc
    have hdm := Nat.div_add_mod j c
    have hlen : j % c < ((R.drop (c * (j / c))).take c).length := by
      simp only [List.length_take, List.length_drop]; omega
    have := congrArg (·[j % c]?) (fc_prefixb_sound _ _ (h (j / c) hi))
    simp only [List.getElem?_take, hlen, ite_true, hr, List.getElem?_drop] at this
    rwa [hdm] at this
  · rename_i hj
    exact (List.getElem?_eq_none (by omega)).symm

/-- A chunk of a list defined by a formula, without the indices before it. -/
theorem fc_range_chunk {β : Type} (f : Nat → β) (n s c : Nat) :
    (((List.range n).map f).drop s).take c = (List.range' s (min c (n - s))).map f := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  by_cases h1 : j < c <;> by_cases h2 : s + j < n <;> by_cases h3 : j < min c (n - s) <;>
    simp [h1, h2, h3] <;> omega

theorem fc_flatMap_wordToBytesLE_length (ws : List (BitVec 32)) :
    (ws.flatMap Arm64.Program.wordToBytesLE).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [Arm64.Program.wordToBytesLE]
    omega

end SimdJson.Exe.FileContents
