import SimdJson.Proofs.Stage2IndexAdj
import SimdJson.Model.Stage2Number

/-!
# No index entry inside a scalar run (`IndexScalarRunStatement`)

Companion of `index_after_scalar`: Stage 1 emits nothing strictly inside a run of scalar bytes
that starts at an emitted position (`emitAt_scalar_run_interior`), and its index list is strictly
increasing, so the entry after `j` is at or past the end of the run.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Proofs.Stage1Compose

/-- The list form of `IndexScalarRunStatement`, for any byte function `g` and length `n`. -/
theorem filter_emitAt_scalar_run (g : Nat → UInt8) (n : Nat)
    (j : Nat) (hj : j < ((List.range n).filter (emitAt g {})).length) (t : Nat)
    (hrun : ∀ i, ((List.range n).filter (emitAt g {}))[j] ≤ i → i < t →
      isScalarByte (g i) = true)
    (hj' : j + 1 < ((List.range n).filter (emitAt g {})).length) :
    t ≤ ((List.range n).filter (emitAt g {}))[j + 1] := by
  have hmem : ∀ x, x ∈ (List.range n).filter (emitAt g {}) ↔ x < n ∧ emitAt g {} x = true := by
    intro x; rw [List.mem_filter, List.mem_range]
  have hpe := ((hmem _).mp (List.getElem_mem hj)).2
  have hne := ((hmem _).mp (List.getElem_mem hj')).2
  have hlt : ((List.range n).filter (emitAt g {}))[j] <
      ((List.range n).filter (emitAt g {}))[j + 1] :=
    List.pairwise_iff_getElem.mp (List.Pairwise.filter _ List.pairwise_lt_range) j (j + 1) hj hj'
      (by omega)
  refine Nat.le_of_not_lt (fun h => ?_)
  have := emitAt_scalar_run_interior _ _ _ _ hpe hrun _ hlt h
  rw [hne] at this
  cases this

theorem index_scalar_run : IndexScalarRunStatement := by
  intro input
  simp only [stage1IndexGlobal_eq_scan]
  intro j hj t _ht hrun hj'
  simp only [List.getElem_toArray, List.size_toArray] at hj hj' hrun ⊢
  simp only [getD_eq_get!] at hrun
  exact filter_emitAt_scalar_run input.get! input.size j hj t hrun hj'

end SimdJson.Model.Stage2
