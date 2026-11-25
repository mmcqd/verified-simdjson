import SimdJson.Proofs.SlowString.Loop
import SimdJson.Proofs.SlowString.Rejects

/-!
# What lies between a quote entry of Stage 1 and the next entry

If index entry `j` is a quote at `p` and entry `j + 1` is at `q`, the scanner was not escaped at
`p` (an escaped byte outside a string is always inside a scalar, hence not emitted), so after `p`
it is either inside a string (`S1`: the bytes up to `q` form a string content and `q` is a quote)
or at a token boundary (`C0`: the bytes up to `q` are whitespace).
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Proofs.ModelCorrect

/-- Reachable scanner states: escaped outside a string only inside a scalar. -/
def Inv (st : Stage1State) : Prop :=
  st.escaped = true → st.inString = false → st.prevWasScalar = true

theorem inv_step (st : Stage1State) (b : UInt8) : Inv (stage1StepGlobal st b).2 := by
  obtain ⟨a, e, p⟩ := st
  unfold Inv
  by_cases h5 : b = 0x5c
  · subst h5
    cases a <;> cases e <;> simp [stage1StepGlobal, isStructuralOp, isWhitespace]
  · have h5' : (b == 0x5c) = false := by simpa using h5
    simp only [stage1StepGlobal, h5', Bool.and_false]
    cases a <;> simp <;> split <;> (try split) <;> (try split) <;> simp

theorem ix_split : ∀ (l : List UInt8) (st : Stage1State) (off j p q : Nat), Inv st →
    (ix st l off)[j]? = some p → (ix st l off)[j + 1]? = some q →
    ∃ A b B st', l = A ++ b :: B ∧ p = off + A.length ∧ Inv st' ∧
      (stage1StepGlobal st' b).1 = true ∧
      ∃ post, ix (stage1StepGlobal st' b).2 B (p + 1) = q :: post
  | [], st, off, j, p, q, _, hp, _ => by simp [ix] at hp
  | b :: t, st, off, j, p, q, hI, hp, hq => by
    by_cases he : (stage1StepGlobal st b).1 = true
    · have hix : ix st (b :: t) off = off :: ix (stage1StepGlobal st b).2 t (off + 1) := by
        simp [ix, he]
      rw [hix] at hp hq
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        simp only [Nat.zero_add, List.getElem?_cons_succ] at hq
        refine ⟨[], b, t, st, rfl, by simp, hI, he, ?_⟩
        cases h : ix (stage1StepGlobal st b).2 t (off + 1) with
        | nil => rw [h] at hq; simp at hq
        | cons a post =>
          rw [h] at hq; simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq; exact ⟨post, rfl⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hp hq
        obtain ⟨A, b', B, st', hl, hpA, hI', he', post⟩ :=
          ix_split t _ (off + 1) j p q (inv_step st b) hp hq
        exact ⟨b :: A, b', B, st', by simp [hl], by simp; omega, hI', he', post⟩
    · have hix : ix st (b :: t) off = ix (stage1StepGlobal st b).2 t (off + 1) := by
        simp [ix, he]
      rw [hix] at hp hq
      obtain ⟨A, b', B, st', hl, hpA, hI', he', post⟩ :=
        ix_split t _ (off + 1) j p q (inv_step st b) hp hq
      exact ⟨b :: A, b', B, st', by simp [hl], by simp; omega, hI', he', post⟩

theorem after_quote (st : Stage1State) (hI : Inv st) (he : (stage1StepGlobal st 0x22).1 = true) :
    (stage1StepGlobal st 0x22).2 = C0 ∨ (stage1StepGlobal st 0x22).2 = S1 := by
  obtain ⟨a, e, p⟩ := st
  cases a <;> cases e <;> cases p <;>
    simp_all [Inv, stage1StepGlobal, C0, S1, isStructuralOp, isWhitespace]

theorem strTok_plain : ∀ w : List UInt8, (∀ y ∈ w, y ≠ 0x22 ∧ y ≠ 0x5c) → strTok w = true
  | [], _ => rfl
  | b :: t, h => by
    have hb := h b (by simp)
    rw [strTok_cons_plain hb.1 hb.2]
    exact strTok_plain t (fun y hy => h y (by simp [hy]))

/-- The bytes between a quote entry and the next entry. -/
theorem content_shape (input : ByteArray) (j : Nat)
    (hj : j + 1 < (inputOf input).idx.size)
    (hp : byte (inputOf input) (inputOf input).idx[j] = 0x22) :
    ∃ c x tail, (inputOf input).bytes.toList.drop ((inputOf input).idx[j] + 1) = c ++ x :: tail ∧
      (inputOf input).idx[j + 1] = (inputOf input).idx[j] + 1 + c.length ∧ strTok c = true ∧
      (x = 0x22 ∨ ∀ y ∈ c, y ≠ 0x5c) := by
  have hL : (inputOf input).bytes.toList = input.data.toList := rfl
  have hix := indices_eq_ix input
  have hpj : (ix C0 input.data.toList 0)[j]? = some (inputOf input).idx[j] := by
    rw [← hix]; simp [inputOf]
  have hqj : (ix C0 input.data.toList 0)[j + 1]? = some (inputOf input).idx[j + 1] := by
    rw [← hix]; simp [inputOf]
  obtain ⟨A, b, B, st', hl, hpA, hI, he, post, hpost⟩ :=
    ix_split _ C0 0 j _ _ (by simp [Inv, C0]) hpj hqj
  rw [Nat.zero_add] at hpA
  have hdrop : (inputOf input).bytes.toList.drop (inputOf input).idx[j] = b :: B := by
    rw [hL, hl, hpA, List.drop_left]
  have hb : b = 0x22 := by rw [← byte_of_drop _ hdrop, hp]
  subst hb
  have hdrop1 : (inputOf input).bytes.toList.drop ((inputOf input).idx[j] + 1) = B :=
    drop_succ_of_cons hdrop
  rcases after_quote st' hI he with hs | hs <;> rw [hs] at hpost
  · -- a closing quote at `p`: whitespace up to the next entry
    obtain ⟨w, hw, hall⟩ := skipWs_split' B
    rw [ix_skipWs] at hpost
    cases hsk : skipWs B with
    | nil => rw [hsk] at hpost; simp [ix] at hpost
    | cons y r =>
      rw [hsk, ix_C0_nonws (skipWs_head hsk)] at hpost
      simp only [List.cons.injEq] at hpost
      rw [hsk] at hw
      have hwl : B.length = w.length + r.length + 1 := by rw [hw]; simp; omega
      refine ⟨w, y, r, by rw [hdrop1, hw], ?_, ?_, Or.inr ?_⟩
      · rw [← hpost.1, hwl]; simp
      · apply strTok_plain
        intro z hz
        have := hall z hz
        rw [isWhitespace_iff] at this
        rcases this with rfl | rfl | rfl | rfl <;> decide
      · intro z hz
        have := hall z hz
        rw [isWhitespace_iff] at this
        rcases this with rfl | rfl | rfl | rfl <;> decide
  · -- an opening quote: a string content up to a closing quote
    obtain ⟨c, r, hB, hc, hq, -⟩ := ix_str_bwd B _ _ _ hpost
    exact ⟨c, 0x22, r, by rw [hdrop1, hB], hq.symm ▸ rfl, hc, Or.inl rfl⟩

end SimdJson.Proofs.SlowString
