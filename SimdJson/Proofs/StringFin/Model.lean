import SimdJson.Proofs.StringFin.Exit

/-!
# `.Lstring_slow`, escape path: the model facts at the call

`SlowStringCorrectStatement`, `SlowStringBoundedStatement` and `sf_quote` for the index entries
`σ.k - 1` (the opening quote `p`) and `σ.k` (`q`), and `stringAt` on the escape path.
-/

namespace SimdJson.Stage2

open SimdJson.Spec SimdJson.Model.Stage2
open SimdJson.Stage2.NumMant (numRd)

theorem sf_idx_congr (c : Call) (a b : Nat) (ha : a < (inputOf c.input).idx.size)
    (hb : b < (inputOf c.input).idx.size) (h : a = b) :
    (inputOf c.input).idx[a] = (inputOf c.input).idx[b] := by subst h; rfl

theorem sf_model (hDec : SlowStringCorrectStatement) (hBnd : SlowStringBoundedStatement)
    (c : Call) (hwf : c.WellFormed) (k p bs q : Nat) (hk1 : 1 ≤ k) (hk : k < (inputOf c.input).idx.size)
    (hp : (inputOf c.input).idx.getD (k - 1) 0 = p) (hq : (inputOf c.input).idx[k] = q)
    (hquote : byte (inputOf c.input) p = 0x22) (hpb : p < bs) (hbq : bs < q)
    (hnb : ∀ i, p ≤ i → i < bs → byte (inputOf c.input) i ≠ 0x5c) :
    slowString (inputOf c.input) (numRd c) p q bs =
        (unescape ((inputOf c.input).bytes.extract (p + 1) q).toList).map
          (fun (out, cf) => (out, cf, firstBackslash (inputOf c.input) q)) ∧
      slowSegIn (inputOf c.input) (numRd c) q (2 * (inputOf c.input).bytes.size + 8) (p + 1)
        (firstBackslash (inputOf c.input) bs) = true ∧
      (numRd c q = 0x22 ∨ q ≤ firstBackslash (inputOf c.input) bs) := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hjs : j + 1 < (inputOf c.input).idx.size := by rw [← hj]; exact hk
  have hpj : (inputOf c.input).idx[j] = p := by
    have e : (inputOf c.input).idx.getD j 0 = p := by
      rw [← hp]; congr 1; omega
    rw [← e]; simp only [Array.getD, dif_pos (show j < (inputOf c.input).idx.size by omega)]
    rfl
  have hqj : (inputOf c.input).idx[j + 1] = q := by
    rw [← hq]; exact sf_idx_congr c _ _ hjs hk hj.symm
  have hpad : (c.padding.map UInt8.ofBitVec).length = 64 := by simp [hwf.padding_length]
  have h1 := hDec c.input (c.padding.map UInt8.ofBitVec) j bs hpad hjs (by rw [hpj]; exact hquote)
    (by rw [hpj]; omega) (by rw [hqj]; omega) (by rw [hpj]; exact hnb)
  have h2 := hBnd c.input (c.padding.map UInt8.ofBitVec) j bs hpad hjs (by rw [hpj]; exact hquote)
    (by rw [hpj]; omega) (by rw [hqj]; omega) (by rw [hpj]; exact hnb)
  have h3 := sf_quote c.input j bs hjs (by rw [hpj]; exact hquote)
    (by rw [hpj]; omega) (by rw [hqj]; omega) (by rw [hpj]; exact hnb)
  rw [hpj, hqj] at h1 h2
  rw [hqj] at h3
  have hqs : q < (inputOf c.input).bytes.size := by
    rw [← hqj]; exact (index_facts c.input).2 (j + 1) hjs
  have hrd : numRd c q = byte (inputOf c.input) q := by
    show bufByte _ _ q = _
    simp only [bufByte]; rw [if_pos hqs]
  refine ⟨h1, h2, ?_⟩
  rw [hrd]; exact h3

/-- `stringAt` on the escape path, past the entry check. -/
theorem sf_stringAt (inp : Input) (σ : S) (p : Nat) (hk : σ.k < inp.idx.size)
    (hbq : σ.bs < inp.idx[σ.k]) (hpb : p + 1 ≤ σ.bs) :
    stringAt inp σ p =
      match unescape (inp.bytes.extract (p + 1) inp.idx[σ.k]).toList with
      | none => none
      | some (out, c) => some (pushString { σ with k := σ.k + 1 } out c (firstBackslash inp inp.idx[σ.k])) := by
  unfold stringAt
  rw [dif_pos hk]
  simp only
  rw [if_pos hbq, if_neg (by omega)]
  rfl

/-- `stringAt` when the entry check fails. -/
theorem sf_stringAt_fail (inp : Input) (σ : S) (p : Nat) (hk : σ.k < inp.idx.size)
    (hbq : σ.bs < inp.idx[σ.k]) (hpb : σ.bs < p + 1) : stringAt inp σ p = none := by
  unfold stringAt
  rw [dif_pos hk]
  simp only
  rw [if_pos hbq, if_pos hpb]

end SimdJson.Stage2
