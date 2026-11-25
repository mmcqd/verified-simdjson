import SimdJson.Proofs.SlowString.Bound
import SimdJson.Proofs.Stage2SlowStringCorrect

/-!
# The escape loop's lookups stay inside the string (`SlowStringBoundedStatement`)

Same shape as `slow_string_correct`: `content_shape` splits the bytes after the quote at `p`
into a Stage 1 string content up to `q`, and `loop_in`, started at `p + 1`, shows every backslash
lookup is at a cursor `≤ q`.
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Proofs.ModelCorrect

theorem slow_bounded_core (inp : Input) (pad : List UInt8) (p q bs : Nat) (c : List UInt8)
    (x : UInt8) (tail : List UInt8) (hL : inp.bytes.toList.drop (p + 1) = c ++ x :: tail)
    (hq : q = p + 1 + c.length) (hs : strTok c = true) (hx : x = 0x22 ∨ ∀ y ∈ c, y ≠ 0x5c)
    (hpb : p < bs) (hbq : bs < q) (hnb : ∀ i, p ≤ i → i < bs → byte inp i ≠ 0x5c) :
    slowSegIn inp (bufByte inp pad) q (2 * inp.bytes.size + 8) (p + 1)
      (firstBackslash inp bs) = true := by
  have hsize : q < inp.bytes.size := by
    have := congrArg List.length hL
    simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
    omega
  have hrd : ∀ k, k ≤ q → bufByte inp pad k = byte inp k := by
    intro k hk; simp only [bufByte]; rw [if_pos (by omega)]
  have hfb : firstBackslash inp bs = firstBackslash inp (p + 1) := by
    have := fb_shift inp (bs - (p + 1)) (p + 1)
      (fun k h1 h2 => hnb k (by omega) (by omega)) (by omega)
    rw [this]; congr 1; omega
  rw [hfb]
  exact (loop_in inp (bufByte inp pad) q x tail hrd (2 * inp.bytes.size + 8) (p + 1) c
    hL hq hs hx).1

theorem slow_string_bounded : SlowStringBoundedStatement := by
  intro input pad j bs hpad
  dsimp only
  intro hj hpq hpb hbq hnb
  obtain ⟨c, x, tail, hL, hq, hs, hx⟩ := content_shape input j hj hpq
  exact slow_bounded_core _ pad _ _ bs c x tail hL hq hs hx hpb hbq hnb

end SimdJson.Proofs.SlowString

namespace SimdJson.Model.Stage2

/-- **The escape loop's backslash lookups stay at or before the closing position.** -/
theorem slow_string_bounded : SlowStringBoundedStatement :=
  SimdJson.Proofs.SlowString.slow_string_bounded

end SimdJson.Model.Stage2
