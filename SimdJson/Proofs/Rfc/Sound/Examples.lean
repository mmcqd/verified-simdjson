import SimdJson.Spec.Grammar

/-!
# Two derivations in the grammar, by hand

A check that the rules of `Spec/Grammar.lean` derive what they should, with the values they
should: ` [1, 2.50e-3]` and `{"a\n":"é"}`.
-/

namespace SimdJson.Proofs.Rfc.Sound

open SimdJson.Spec SimdJson.Spec.Grammar

/-- ` [1, 2.50e-3]` -/
example : JsonText [0x20, 0x5B, 0x31, 0x2C, 0x20, 0x32, 0x2E, 0x35, 0x30, 0x65, 0x2D, 0x33, 0x5D]
    (.array [.number ⟨false, 1, 0, true⟩, .number ⟨false, 250, -5, false⟩]) := by
  have ws0 : Ws [] := by unfold Ws; decide
  have ws1 : Ws [0x20] := by unfold Ws; decide
  have d1 : Digits [0x31] 1 := Digits.single 1 (by decide)
  have d2 : Digits [0x32] 2 := Digits.single 2 (by decide)
  have d25 : Digits [0x32, 0x35] 25 := Digits.snoc (s := [0x32]) 5 d2 (by decide)
  have d250 : Digits [0x32, 0x35, 0x30] 250 := Digits.snoc (s := [0x32, 0x35]) 0 d25 (by decide)
  have d5 : Digits [0x35] 5 := Digits.single 5 (by decide)
  have d50 : Digits [0x35, 0x30] 50 := Digits.snoc (s := [0x35]) 0 d5 (by decide)
  have d3 : Digits [0x33] 3 := Digits.single 3 (by decide)
  -- `1`: int `1`, no fraction, no exponent
  have n1 : Number [0x31] ⟨false, 1, 0, true⟩ :=
    Number.mk (int := [0x31]) Minus.absent ⟨⟨1, d1⟩, Or.inr (by decide)⟩ Frac.absent Exp.absent d1
  -- `2.50e-3`: int `2`, fraction `50`, exponent `-3`; 250 · 10^(-3 - 2)
  have n2 : Number [0x32, 0x2E, 0x35, 0x30, 0x65, 0x2D, 0x33] ⟨false, 250, -5, false⟩ :=
    Number.mk (int := [0x32]) Minus.absent ⟨⟨2, d2⟩, Or.inr (by decide)⟩ (Frac.present d50)
      (Exp.minus (Or.inl rfl) d3) d250
  have more : MoreElements ([0x2C, 0x20] ++ [0x32, 0x2E, 0x35, 0x30, 0x65, 0x2D, 0x33] ++ [])
      [.number ⟨false, 250, -5, false⟩] :=
    MoreElements.cons ⟨[], [0x20], ws0, ws1, rfl⟩ (Value.number n2) MoreElements.nil
  have arr := Value.array (open_ := [0x5B]) (close := [0x5D]) ⟨[], [], ws0, ws0, rfl⟩
    (Elements.some (Value.number n1) more) ⟨[], [], ws0, ws0, rfl⟩
  exact ⟨[0x20], _, [], ws1, arr, ws0, rfl⟩

/-- `{"a\n":"é"}` (`é` is `C3 A9` in UTF-8) -/
example : JsonText [0x7B, 0x22, 0x61, 0x5C, 0x6E, 0x22, 0x3A, 0x22, 0xC3, 0xA9, 0x22, 0x7D]
    (.object [([0x61, 0x0A], .string [0xC3, 0xA9])]) := by
  have ws0 : Ws [] := by unfold Ws; decide
  have key : Chars [0x61, 0x5C, 0x6E] [0x61, 0x0A] :=
    Chars.unescaped 0x61 (by decide) (by decide) (by decide) (Chars.escape Escape.lineFeed .nil)
  have str : Chars [0xC3, 0xA9] [0xC3, 0xA9] :=
    Chars.unescaped 0xC3 (by decide) (by decide) (by decide)
      (Chars.unescaped 0xA9 (by decide) (by decide) (by decide) .nil)
  have mem := Members.some (colon := [0x3A]) (Str.mk key) ⟨[], [], ws0, ws0, rfl⟩
    (Value.string (Str.mk str)) MoreMembers.nil
  have obj := Value.object (open_ := [0x7B]) (close := [0x7D]) ⟨[], [], ws0, ws0, rfl⟩ mem
    ⟨[], [], ws0, ws0, rfl⟩
  exact ⟨[], _, [], ws0, obj, ws0, rfl⟩

end SimdJson.Proofs.Rfc.Sound
