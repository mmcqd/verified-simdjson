import SimdJson.Proofs.StringFin.Str
import SimdJson.Proofs.Stage2SlowStringCorrect

/-!
# `.Lstring_slow`, escape path: model facts

No backslash between a cursor and its `firstBackslash`; the loop's `quote` fact (the closing
entry is a quote, or there is no backslash before it) from `content_shape`.
-/

namespace SimdJson.Stage2

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Proofs.ModelCorrect

theorem sf_fb_free (inp : Input) : ∀ (n a : Nat), inp.bytes.size - a ≤ n →
    ∀ i, a ≤ i → i < firstBackslash inp a → byte inp i ≠ 0x5c
  | 0, a, h, i, h1, h2 => by
    rw [fb_ge_size inp (by omega)] at h2; omega
  | n + 1, a, h, i, h1, h2 => by
    by_cases ha : a < inp.bytes.size
    · rw [fb_step inp ha] at h2
      by_cases hb : byte inp a = 0x5c
      · simp [hb] at h2; omega
      · have hb' : (byte inp a == 0x5c) = false := by simpa using hb
        rw [hb'] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        by_cases hi : i = a
        · subst hi; exact hb
        · exact sf_fb_free inp n (a + 1) (by omega) i (by omega) h2
    · rw [fb_ge_size inp (by omega)] at h2; omega

/-- The loop's `quote` field and the shape facts, for a quote entry `p` and the next entry `q`. -/
theorem sf_quote (input : ByteArray) (j bs : Nat) (hj : j + 1 < (inputOf input).idx.size)
    (hp : byte (inputOf input) (inputOf input).idx[j] = 0x22)
    (hpb : (inputOf input).idx[j] < bs) (hbq : bs < (inputOf input).idx[j + 1])
    (hnb : ∀ i, (inputOf input).idx[j] ≤ i → i < bs → byte (inputOf input) i ≠ 0x5c) :
    byte (inputOf input) (inputOf input).idx[j + 1] = 0x22 ∨
      (inputOf input).idx[j + 1] ≤ firstBackslash (inputOf input) bs := by
  obtain ⟨c, x, tail, hL, hq, _, hx⟩ := SimdJson.Proofs.SlowString.content_shape input j hj hp
  have hsize : (inputOf input).idx[j + 1] < (inputOf input).bytes.size := by
    have := congrArg List.length hL
    simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
    omega
  have hfb : firstBackslash (inputOf input) bs = firstBackslash (inputOf input) ((inputOf input).idx[j] + 1) := by
    have := SimdJson.Proofs.SlowString.fb_shift (inputOf input) (bs - ((inputOf input).idx[j] + 1))
      ((inputOf input).idx[j] + 1) (fun k h1 h2 => hnb k (by omega) (by omega)) (by omega)
    rw [this]; congr 1; omega
  rcases hx with hx | hx
  · left
    subst hx
    have hd : (inputOf input).bytes.toList.drop ((inputOf input).idx[j] + 1 + c.length) =
        0x22 :: tail := by
      rw [← List.drop_drop, hL]; simp
    rw [hq]; exact byte_of_drop _ hd
  · right
    rw [hfb, fb_skip (inputOf input) c hL hx, ← hq]
    exact (fb_le (inputOf input) _ _ (Nat.le_refl _) (by omega)).1

end SimdJson.Stage2
