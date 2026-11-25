import SimdJson.Proofs.Stage2ArrLit
import SimdJson.Proofs.Stage2NumberPure
import SimdJson.Proofs.NumMant.Steps

/-!
# The array number handler: model facts

* `an_step`: the model's step on a number in an array, through `numberValue`;
* `AnNext`, `an_next_of_emit`: what the kernel may rely on after the fast parser emitted a number
  whose following byte (as the kernel read it, input or padding) is at `q`: either the model
  accepts the number and the next index entry is that byte (when it is structural), or the model
  rejects it and there is no further index entry;
* `an_fast`: `fast_number` at the buffer the kernel reads (`numRd c`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberValue numberAt terminatedAt isStructural isScalarByte index_facts fastNumber FastResult)
open SimdJson.Stage2.NumMant (numRd)

/-- The model's step on a number in an array. -/
theorem an_step (inp : Input) (σ : S) (p : Nat) (hcls : classAt inp p ∈ [1, 8]) :
    step inp (.arrValue p) σ =
      match numberValue inp p false with
      | none => .fail
      | some dn => .next .arrCont (pushNumber σ dn) := by
  have h : Stage2Tables.valueClass (byte inp p).toNat = 1 ∨
      Stage2Tables.valueClass (byte inp p).toNat = 8 := by
    simpa [classAt] using hcls
  show SimdJson.Model.Stage2.value inp σ p 1 .arrCont = _
  unfold SimdJson.Model.Stage2.value numberValue
  rw [if_pos h]
  cases numberAt inp p with
  | none => rfl
  | some x =>
    obtain ⟨d, q⟩ := x
    by_cases ht : terminatedAt inp q = true
    · simp [ht]
    · simp [ht]

/-- After a number `dn` whose following byte is at `q`: the model accepts it and the next index
    entry is that byte if it is structural; or the model rejects it and no index entry is left. -/
def AnNext (c : Call) (σ : S) (p : Nat) (dn : DomNumber) (q : Nat) : Prop :=
  (numberValue (inputOf c.input) p false = some dn ∧ q < c.input.size ∧
    (isStructural (byte (inputOf c.input) q) = true →
      ∃ h : σ.k < c.indices.size, c.indices[σ.k] = q)) ∨
  (numberValue (inputOf c.input) p false = none ∧ σ.k = c.indices.size)

theorem an_next_of_emit (c : Call) (σ : S) (p : Nat) (dn : DomNumber) (q : Nat)
    (hk1 : 1 ≤ σ.k) (hkn : σ.k ≤ c.indices.size)
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hpq : p < q)
    (hscal : ∀ i, p ≤ i → i < q → i < c.input.size →
      isScalarByte (byte (inputOf c.input) i) = true)
    (hin : q < c.input.size →
      numberAt (inputOf c.input) p = some (dn, q) ∧ terminatedAt (inputOf c.input) q = true)
    (hout : c.input.size ≤ q → numberValue (inputOf c.input) p false = none) :
    AnNext c σ p dn q := by
  have hj : σ.k - 1 < c.indices.size := by omega
  have hpj : c.indices[σ.k - 1] = p := by rw [← hp, idx_getD_eq c hj]
  by_cases hq : q < c.input.size
  · left
    obtain ⟨h1, h2⟩ := hin hq
    refine ⟨by simp [numberValue, h1, h2], hq, ?_⟩
    intro hst
    have h := SimdJson.Model.Stage2.index_after_scalar c.input (σ.k - 1) hj q
      (by rw [show (stage1IndexGlobal c.input).indices[σ.k - 1] = c.indices[σ.k - 1] from rfl,
        hpj]; exact hpq) hq
      (fun i h1 h2 => by
        have h1' : p ≤ i := by rw [← hpj]; exact h1
        exact hscal i h1' h2 (by omega)) hst
    obtain ⟨hlt, h⟩ := h
    have hlt' : σ.k < c.indices.size := by
      have : σ.k - 1 + 1 = σ.k := by omega
      rw [this] at hlt; exact hlt
    refine ⟨hlt', ?_⟩
    simp only [show σ.k - 1 + 1 = σ.k by omega] at h
    exact h
  · right
    refine ⟨hout (by omega), ?_⟩
    refine Nat.le_antisymm hkn (Nat.not_lt.mp fun hlt => ?_)
    have h := SimdJson.Model.Stage2.index_scalar_run c.input (σ.k - 1) hj c.input.size
      (Nat.le_refl _)
      (fun i h1 h2 => by
        have h1' : p ≤ i := by rw [← hpj]; exact h1
        exact hscal i h1' (by omega) h2)
      (by show σ.k - 1 + 1 < c.indices.size; omega)
    have h2 := (index_facts c.input).2 σ.k hlt
    simp only [show σ.k - 1 + 1 = σ.k by omega] at h
    exact absurd h (Nat.not_le.mpr h2)

/-- `fast_number` at the bytes the kernel reads. -/
theorem an_fast (c : Call) (hwf : c.WellFormed) (p : Nat) (hp : p < c.input.size) :
    match fastNumber (inputOf c.input) (numRd c) p with
    | .generic => True
    | .fail => numberValue (inputOf c.input) p false = none
    | .emit d q =>
      p < q ∧ q ≤ p + 27 ∧
      (∀ i, p ≤ i → i < q → i < c.input.size → isScalarByte (byte (inputOf c.input) i) = true) ∧
      (q < c.input.size → numberAt (inputOf c.input) p = some (d, q) ∧
        terminatedAt (inputOf c.input) q = true) ∧
      (c.input.size ≤ q → numberValue (inputOf c.input) p false = none) :=
  SimdJson.Proofs.fast_number (inputOf c.input) (c.padding.map UInt8.ofBitVec) p hp
    hwf.size_lt_2GiB (by simp [hwf.padding_length])

/-- The emit case of `an_fast`, as `AnNext`, for a number at an array value. -/
theorem an_next_emit (c : Call) (hwf : c.WellFormed) (σ : S) (p : Nat) (dn : DomNumber) (q : Nat)
    (hk1 : 1 ≤ σ.k) (hkn : σ.k ≤ c.indices.size)
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hpn : p < c.input.size)
    (hF : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) :
    AnNext c σ p dn q ∧ q ≤ p + 27 := by
  have h := an_fast c hwf p hpn
  rw [hF] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨an_next_of_emit c σ p dn q hk1 hkn hp h1 h3 h4 h5, h2⟩

/-- The fail case of `an_fast`. -/
theorem an_fail_fast (c : Call) (hwf : c.WellFormed) (p : Nat) (hpn : p < c.input.size)
    (hF : fastNumber (inputOf c.input) (numRd c) p = .fail) :
    numberValue (inputOf c.input) p false = none := by
  have h := an_fast c hwf p hpn
  rw [hF] at h
  exact h

end SimdJson.Stage2
