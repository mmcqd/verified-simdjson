import SimdJson.Model.Stage2
import SimdJson.Proofs.Stage1Compose

/-!
# The index entry after a scalar (`IndexAfterScalarStatement`)

Stage 1's index list is `(List.range input.size).filter (emitAt input.get! {})`
(`stage1IndexGlobal_eq_scan`). If position `p` is emitted and starts a run of scalar bytes
(no whitespace, structural, quote or backslash) up to `t`, then the scanner is outside a string
and unescaped at every position of `(p, t]`, with `prevWasScalar` set, so it emits nothing in
`(p, t)` and emits `t` when `t` holds a structural byte. Consecutive elements of a strictly
increasing list with no element strictly between them are adjacent.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Proofs.Stage1Compose

/-- The scanner state inside a scalar run: outside strings, unescaped, after a scalar byte. -/
def scalarRunState : Stage1State := { inString := false, escaped := false, prevWasScalar := true }

theorem isScalarByte_spec {b : UInt8} (h : isScalarByte b = true) :
    isWhitespace b = false ∧ isStructuralOp b = false ∧ b ≠ 0x22 ∧ b ≠ 0x5c := by
  simp only [isScalarByte, isStructural, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, h4⟩

/-- An emitted scalar byte is read outside a string. -/
theorem emitAt_scalar_not_inString (g : Nat → UInt8) (st0 : Stage1State) (p : Nat)
    (he : emitAt g st0 p = true) (hs : isScalarByte (g p) = true) :
    (stateAt g st0 p).inString = false := by
  obtain ⟨_, _, hq, _⟩ := isScalarByte_spec hs
  revert he
  unfold emitAt stage1StepGlobal
  cases (stateAt g st0 p).inString
  · intro _; rfl
  · simp [hq]

/-- After a scalar byte read outside a string, the state is `scalarRunState`. -/
theorem step_scalar_outside (st : Stage1State) (b : UInt8) (hin : st.inString = false)
    (hs : isScalarByte b = true) :
    (stage1StepGlobal st b).2 = scalarRunState ∧
      (stage1StepGlobal st b).1 = !st.prevWasScalar := by
  obtain ⟨hw, hso, hq, hb⟩ := isScalarByte_spec hs
  unfold stage1StepGlobal
  simp [hin, hw, hso, hq, hb, scalarRunState]

/-- Through a scalar run that starts at an emitted position `p`, the state at every position of
    `(p, t]` is `scalarRunState`. -/
theorem stateAt_scalar_run (g : Nat → UInt8) (st0 : Stage1State) (p t : Nat)
    (he : emitAt g st0 p = true) (hrun : ∀ i, p ≤ i → i < t → isScalarByte (g i) = true) :
    ∀ k, p < k → k ≤ t → stateAt g st0 k = scalarRunState := by
  intro k hpk hkt
  induction k with
  | zero => omega
  | succ k ih =>
    show (stage1StepGlobal (stateAt g st0 k) (g k)).2 = scalarRunState
    have hs := hrun k (by omega) (by omega)
    by_cases hk : p < k
    · rw [ih hk (by omega)]
      exact (step_scalar_outside _ _ rfl hs).1
    · have : k = p := by omega
      subst this
      exact (step_scalar_outside _ _ (emitAt_scalar_not_inString g st0 k he hs) hs).1

theorem emitAt_scalar_run_interior (g : Nat → UInt8) (st0 : Stage1State) (p t : Nat)
    (he : emitAt g st0 p = true) (hrun : ∀ i, p ≤ i → i < t → isScalarByte (g i) = true)
    (k : Nat) (hpk : p < k) (hkt : k < t) : emitAt g st0 k = false := by
  unfold emitAt
  rw [stateAt_scalar_run g st0 p t he hrun k hpk (by omega)]
  rw [(step_scalar_outside _ _ rfl (hrun k (by omega) hkt)).2]
  rfl

theorem emitAt_scalar_run_end (g : Nat → UInt8) (st0 : Stage1State) (p t : Nat)
    (he : emitAt g st0 p = true) (hrun : ∀ i, p ≤ i → i < t → isScalarByte (g i) = true)
    (hpt : p < t) (hst : isStructuralOp (g t) = true) : emitAt g st0 t = true := by
  unfold emitAt
  rw [stateAt_scalar_run g st0 p t he hrun t hpt (Nat.le_refl t)]
  unfold stage1StepGlobal
  simp only [scalarRunState, hst]
  simp
  split <;> rfl

/-- In a strictly increasing list, if `t ∈ l`, `l[j] < t` and no element lies strictly between
    `l[j]` and `t`, then `l[j + 1] = t`. -/
theorem pairwise_lt_next_eq (l : List Nat) (hl : l.Pairwise (· < ·)) (j : Nat)
    (hj : j < l.length) (t : Nat) (ht : t ∈ l) (hlt : l[j] < t)
    (hgap : ∀ x ∈ l, l[j] < x → x < t → False) :
    ∃ h : j + 1 < l.length, l[j + 1] = t := by
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ht
  have hjm : j < m := by
    rcases Nat.lt_trichotomy j m with h | h | h
    · exact h
    · subst h; omega
    · have := List.pairwise_iff_getElem.mp hl m j hm hj h
      omega
  have hj1 : j + 1 < l.length := by omega
  refine ⟨hj1, ?_⟩
  have h1 : l[j] < l[j + 1] := List.pairwise_iff_getElem.mp hl j (j + 1) hj hj1 (by omega)
  have h2 : l[j + 1] ≤ l[m] := by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hl (j + 1) m hj1 hm h)
    · have : j + 1 = m := by omega
      subst this; exact Nat.le_refl _
  rcases Nat.lt_or_ge l[j + 1] l[m] with h | h
  · exact (hgap _ (List.getElem_mem _) h1 h).elim
  · omega

theorem getD_eq_get! (input : ByteArray) (i : Nat) : input.data.getD i 0 = input.get! i := by
  unfold ByteArray.get!; rfl

/-- `isStructural` (Stage 2 model) is `isStructuralOp` (Stage 1 spec). -/
theorem isStructural_eq (b : UInt8) : isStructural b = isStructuralOp b := rfl

/-- The list form of `IndexAfterScalarStatement`, for any byte function `g` and length `n`. -/
theorem filter_emitAt_after_scalar (g : Nat → UInt8) (n : Nat)
    (j : Nat) (hj : j < ((List.range n).filter (emitAt g {})).length) (t : Nat)
    (hjt : ((List.range n).filter (emitAt g {}))[j] < t) (ht : t < n)
    (hrun : ∀ i, ((List.range n).filter (emitAt g {}))[j] ≤ i → i < t →
      isScalarByte (g i) = true)
    (hst : isStructuralOp (g t) = true) :
    ∃ h : j + 1 < ((List.range n).filter (emitAt g {})).length,
      ((List.range n).filter (emitAt g {}))[j + 1] = t := by
  have hmem : ∀ x, x ∈ (List.range n).filter (emitAt g {}) ↔ x < n ∧ emitAt g {} x = true := by
    intro x; rw [List.mem_filter, List.mem_range]
  have hpe := ((hmem _).mp (List.getElem_mem hj)).2
  refine pairwise_lt_next_eq _ (List.Pairwise.filter _ List.pairwise_lt_range) j hj t
    ((hmem t).mpr ⟨ht, emitAt_scalar_run_end _ _ _ _ hpe hrun hjt hst⟩) hjt
    (fun x hx h1 h2 => ?_)
  have := emitAt_scalar_run_interior _ _ _ _ hpe hrun x h1 h2
  rw [((hmem x).mp hx).2] at this
  cases this

theorem index_after_scalar : IndexAfterScalarStatement := by
  intro input
  simp only [stage1IndexGlobal_eq_scan]
  intro j hj t hjt ht hrun hst
  simp only [List.getElem_toArray, List.size_toArray] at hj hjt hrun ⊢
  simp only [getD_eq_get!] at hrun hst
  rw [isStructural_eq] at hst
  exact filter_emitAt_after_scalar input.get! input.size j hj t hjt ht hrun hst

end SimdJson.Model.Stage2
