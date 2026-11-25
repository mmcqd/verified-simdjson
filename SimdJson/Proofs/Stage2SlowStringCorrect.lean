import SimdJson.Proofs.SlowString.Index

/-!
# The escape loop computes `unescape` (`SlowStringCorrectStatement`)

Between a quote entry `p` of Stage 1 and the next entry `q` lie either a string content (Stage 1
was inside a string after `p`; then `q` is a quote) or only whitespace (`p` closed a string)
(`content_shape`). In both cases the loop `slowSeg` / `slowU`, started at `p + 1`, computes
`unescape` of those bytes (`loop_correct`): every byte it reads before deciding the outcome is at
a position `≤ q`, where the padded reader agrees with the input.
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Proofs.ModelCorrect

theorem fb_shift (inp : Input) : ∀ (m a : Nat), (∀ k, a ≤ k → k < a + m → byte inp k ≠ 0x5c) →
    a + m ≤ inp.bytes.size → firstBackslash inp a = firstBackslash inp (a + m)
  | 0, a, _, _ => rfl
  | m + 1, a, h, hs => by
    rw [fb_step inp (by omega)]
    have : (byte inp a == 0x5c) = false := by simpa using h a (Nat.le_refl _) (by omega)
    rw [this]
    simp only [Bool.false_eq_true, if_false]
    rw [fb_shift inp m (a + 1) (fun k h1 h2 => h k (by omega) (by omega)) (by omega)]
    congr 1; omega

theorem slow_core (inp : Input) (pad : List UInt8) (p q bs : Nat) (c : List UInt8) (x : UInt8)
    (tail : List UInt8) (hL : inp.bytes.toList.drop (p + 1) = c ++ x :: tail)
    (hq : q = p + 1 + c.length) (hs : strTok c = true) (hx : x = 0x22 ∨ ∀ y ∈ c, y ≠ 0x5c)
    (hpb : p < bs) (hbq : bs < q) (hnb : ∀ i, p ≤ i → i < bs → byte inp i ≠ 0x5c) :
    slowString inp (bufByte inp pad) p q bs =
      (unescape (inp.bytes.extract (p + 1) q).toList).map
        (fun (out, c) => (out, c, firstBackslash inp q)) := by
  have hsize : q < inp.bytes.size := by
    have := congrArg List.length hL
    simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
    omega
  have hrd : ∀ k, k ≤ q → bufByte inp pad k = byte inp k := by
    intro k hk; simp only [bufByte]; rw [if_pos (by omega)]
  have hcontent : (inp.bytes.extract (p + 1) q).toList = c := by
    rw [hq]; exact extract_of_drop _ hL
  have hfb : firstBackslash inp bs = firstBackslash inp (p + 1) := by
    have := fb_shift inp (bs - (p + 1)) (p + 1)
      (fun k h1 h2 => hnb k (by omega) (by omega)) (by omega)
    rw [this]; congr 1; omega
  have hmain := (loop_correct inp (bufByte inp pad) q x tail hrd
    (2 * inp.bytes.size + 8) (p + 1) c [] false hL hq hs hx).1 (by omega)
  rw [hcontent]
  unfold slowString
  rw [hfb, hmain]
  cases unescape c <;> simp [res]

theorem slow_string_correct : SlowStringCorrectStatement := by
  intro input pad j bs hpad
  dsimp only
  intro hj hpq hpb hbq hnb
  obtain ⟨c, x, tail, hL, hq, hs, hx⟩ := content_shape input j hj hpq
  exact slow_core _ pad _ _ bs c x tail hL hq hs hx hpb hbq hnb

end SimdJson.Proofs.SlowString

namespace SimdJson.Model.Stage2

/-- **The escape loop computes `unescape`.** -/
theorem slow_string_correct : SlowStringCorrectStatement :=
  SimdJson.Proofs.SlowString.slow_string_correct

end SimdJson.Model.Stage2
