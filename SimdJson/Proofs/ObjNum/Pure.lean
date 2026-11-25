import SimdJson.Proofs.ObjNum.Frame

/-!
# Numbers in objects: what the fast parser's result says about the model

* `on_fast`: `fast_number` for the buffer the kernel reads (`numRd c`);
* `on_scan_ok`: `fastScan_ok` for it (the bounds on the values);
* `on_emit`: if the fast parser emits `dn` with the byte after it at `q`, the model's step and
  the index entries after the number;
* `on_short_f`: the short fraction path has `1 ≤ f ≤ 13` fraction digits.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue numberAt terminatedAt fastNumber fastScan fastMant FastResult FastScan
  Mant isTerminator isStructural isScalarByte digitRun bufByte index_facts)
open SimdJson.Stage2.NumMant (numRd numRd_lt)

theorem on_pad_length (c : Call) (hwf : c.WellFormed) :
    (c.padding.map UInt8.ofBitVec).length = 64 := by
  simp [hwf.padding_length]

/-- `fast_number` for the buffer the kernel reads. -/
theorem on_fast (c : Call) (p : Nat) (hwf : c.WellFormed) (hp : p < c.input.size) :
    match fastNumber (inputOf c.input) (numRd c) p with
    | .generic => True
    | .fail => numberValue (inputOf c.input) p false = none
    | .emit d q =>
      p < q ∧ q ≤ p + 27 ∧
      (∀ i, p ≤ i → i < q → i < (inputOf c.input).bytes.size →
        isScalarByte (byte (inputOf c.input) i) = true) ∧
      (q < (inputOf c.input).bytes.size →
        numberAt (inputOf c.input) p = some (d, q) ∧ terminatedAt (inputOf c.input) q = true) ∧
      ((inputOf c.input).bytes.size ≤ q → numberValue (inputOf c.input) p false = none) :=
  SimdJson.Proofs.fast_number (inputOf c.input) (c.padding.map UInt8.ofBitVec) p hp
    hwf.size_lt_2GiB (on_pad_length c hwf)

/-- `fastScan_ok` for the buffer the kernel reads. -/
theorem on_scan_ok (c : Call) (p : Nat) (hp : p < c.input.size) :
    SimdJson.Proofs.Number.FastOK
      (SimdJson.Proofs.Number.ext (inputOf c.input) (c.padding.map UInt8.ofBitVec)) p
      (fastScan (numRd c) p) := by
  have h := SimdJson.Proofs.Number.fastScan_ok
    (SimdJson.Proofs.Number.ext (inputOf c.input) (c.padding.map UInt8.ofBitVec)) p
    (by rw [SimdJson.Proofs.Number.ext_size]; exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _))
  have he : numRd c = byte (SimdJson.Proofs.Number.ext (inputOf c.input)
      (c.padding.map UInt8.ofBitVec)) :=
    SimdJson.Proofs.Number.bufByte_eq_ext _ _
  rw [he]; exact h

/-- What an emitted number says about the model: its step, and the index entries after it. -/
structure OnEmit (c : Call) (σ : S) (p : Nat) (dn : DomNumber) (q : Nat) : Prop where
  lt : p < q
  inside : q < c.input.size →
    numberValue (inputOf c.input) p false = some dn ∧ numRd c q = byte (inputOf c.input) q ∧
    isTerminator (numRd c q) = true
  outside : c.input.size ≤ q →
    numberValue (inputOf c.input) p false = none ∧ σ.k = c.indices.size
  next : q < c.input.size → isStructural (numRd c q) = true →
    ∃ h : σ.k < c.indices.size, c.indices[σ.k] = q

theorem on_emit (c : Call) (σ : S) (p : Nat) (dn : DomNumber) (q : Nat)
    (hwf : c.WellFormed) (hp : p < c.input.size)
    (hk1 : 1 ≤ σ.k) (hkn : σ.k ≤ c.indices.size)
    (hpat : (inputOf c.input).idx.getD (σ.k - 1) 0 = p)
    (hf : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) : OnEmit c σ p dn q := by
  have h := on_fast c p hwf hp
  rw [hf] at h
  obtain ⟨hpq, _, hsc, hin, hout⟩ := h
  have hsz : (inputOf c.input).bytes.size = c.input.size := rfl
  have hj : σ.k - 1 < c.indices.size := by omega
  have hpj : c.indices[σ.k - 1] = p := by rw [← hpat, idx_getD_eq c hj]
  have hrun : ∀ t, t ≤ q → ∀ i, c.indices[σ.k - 1] ≤ i → i < t → i < c.input.size →
      isScalarByte (c.input.data.getD i 0) = true := by
    intro t ht i hi1 hi2 hi3
    rw [hpj] at hi1
    exact hsc i hi1 (by omega) hi3
  refine ⟨hpq, ?_, ?_, ?_⟩
  · intro hq
    obtain ⟨hna, hta⟩ := hin hq
    have hb := numRd_lt c hq
    refine ⟨?_, hb, ?_⟩
    · simp only [numberValue, hna, Option.bind_some, Bool.false_eq_true, if_false, hta, if_true]
    · rw [hb]
      simp only [terminatedAt, Bool.and_eq_true] at hta
      exact hta.2
  · intro hq
    refine ⟨hout hq, Nat.le_antisymm hkn (Nat.not_lt.mp fun hlt => ?_)⟩
    have h := SimdJson.Model.Stage2.index_scalar_run c.input (σ.k - 1) hj c.input.size
      (Nat.le_refl _) (fun i h1 h2 => hrun q (Nat.le_refl _) i h1 (by omega) h2)
      (by show σ.k - 1 + 1 < c.indices.size; omega)
    have h2 := (index_facts c.input).2 σ.k hlt
    simp only [show σ.k - 1 + 1 = σ.k by omega] at h
    exact absurd h (Nat.not_le.mpr h2)
  · intro hq hst
    rw [numRd_lt c hq] at hst
    have h := SimdJson.Model.Stage2.index_after_scalar c.input (σ.k - 1) hj q
      (by rw [show (stage1IndexGlobal c.input).indices[σ.k - 1] = c.indices[σ.k - 1] from rfl,
        hpj]; exact hpq) hq
      (fun i h1 h2 => hrun _ (Nat.le_refl _) i h1 h2 (by omega)) hst
    obtain ⟨hlt, h⟩ := h
    simp only [show σ.k - 1 + 1 = σ.k by omega] at h ⊢
    exact ⟨by simpa [show σ.k - 1 + 1 = σ.k by omega] using hlt, h⟩

/-- The short fraction path has between one and thirteen fraction digits. -/
theorem on_short_f (rd : Nat → UInt8) (p sig f q : Nat)
    (h : fastMant rd p = .frac false sig f q) : 1 ≤ f ∧ f ≤ 13 := by
  unfold fastMant at h
  dsimp only at h
  repeat' (split at h)
  all_goals try (simp at h; done)
  · injection h with _ _ hf _
    subst hf
    have := NumMant.digitRun_le rd (p + 1) 16
    have := NumMant.digitRun_le rd (p + 1 + digitRun rd (p + 1) 16 + 1) (15 - digitRun rd (p + 1) 16)
    simp only [beq_iff_eq] at *
    omega
  · injection h with _ _ hf _
    subst hf
    have := NumMant.digitRun_le rd p 16
    have := NumMant.digitRun_le rd (p + digitRun rd p 16 + 1) (15 - digitRun rd p 16)
    simp only [beq_iff_eq] at *
    omega

end SimdJson.Stage2
