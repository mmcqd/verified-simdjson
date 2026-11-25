import SimdJson.Proofs.PrintParse.Grammar

/-!
# The printed text is UTF-8

`utf8_print : v.WellFormed → Grammar.Utf8 (printValue v)`.
-/

namespace SimdJson.Proofs.PrintParse

open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Format

/-- Every byte is ASCII. -/
def Ascii (l : List UInt8) : Prop := ∀ b ∈ l, b.toNat < 0x80

theorem ascii_append {a b : List UInt8} (ha : Ascii a) (hb : Ascii b) : Ascii (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem ascii_ite (p : Prop) [Decidable p] {a b : List UInt8} (ha : Ascii a) (hb : Ascii b) :
    Ascii (if p then a else b) := by
  by_cases h : p
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem ascii_natDigits (n : Nat) : Ascii (natDigits n) := natDigits_ascii n

theorem utf8_append {a b : List UInt8} (ha : Utf8 a) (hb : Utf8 b) : Utf8 (a ++ b) := by
  obtain ⟨c1, h1, rfl⟩ := ha
  obtain ⟨c2, h2, rfl⟩ := hb
  refine ⟨c1 ++ c2, fun cp hcp => ?_, by simp⟩
  rcases List.mem_append.mp hcp with h | h
  · exact h1 _ h
  · exact h2 _ h

theorem utf8_ascii {l : List UInt8} (h : Ascii l) : Utf8 l := by
  refine ⟨l.map UInt8.toNat, ?_, ?_⟩
  · intro cp hcp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hcp
    have := h b hb
    unfold IsScalarValue; omega
  · induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.map_cons, List.flatMap_cons]
      rw [utf8Encode_small b (h b (by simp)), ← ih (fun x hx => h x (by simp [hx]))]
      rfl

theorem utf8_flatMap {α : Type} (l : List α) (f : α → List UInt8) (h : ∀ x ∈ l, Utf8 (f x)) :
    Utf8 (l.flatMap f) := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact utf8_append (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem hexDigitChar_ascii (n : Nat) (h : n < 16) : (hexDigitChar n).toNat < 0x80 := by
  unfold hexDigitChar
  by_cases h' : n < 10
  · rw [if_pos h']; simp only [UInt8.toNat_ofNat']; omega
  · rw [if_neg h']; simp only [UInt8.toNat_ofNat']; omega

theorem ascii_printByte (b : UInt8) (h : b.toNat < 0x80) : Ascii (printByte b) := by
  unfold printByte
  by_cases h1 : b = 0x22
  · rw [if_pos h1]; unfold Ascii; decide
  rw [if_neg h1]
  by_cases h2 : b = 0x5C
  · rw [if_pos h2]; unfold Ascii; decide
  rw [if_neg h2]
  by_cases h3 : b < 0x20
  · rw [if_pos h3]
    have a1 := hexDigitChar_ascii (b.toNat / 16) (by omega)
    have a2 := hexDigitChar_ascii (b.toNat % 16) (by omega)
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · exact a1
    · exact a2
  · rw [if_neg h3]
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx; exact h

theorem printByte_high (b : UInt8) (h : 0x80 ≤ b.toNat) : printByte b = [b] := by
  have h1 : b ≠ 0x22 := by intro e; subst e; exact absurd h (by decide)
  have h2 : b ≠ 0x5C := by intro e; subst e; exact absurd h (by decide)
  have h3 : ¬ b < 0x20 := by
    intro e
    have := UInt8.lt_iff_toNat_lt.mp e
    have : (0x20 : UInt8).toNat = 0x20 := rfl
    omega
  simp [printByte, h1, h2, h3]

theorem utf8Encode_high (cp : Nat) (h1 : 0x80 ≤ cp) (h2 : cp < 0x110000) :
    ∀ b ∈ utf8Encode cp, 0x80 ≤ b.toNat := by
  intro b hb
  unfold utf8Encode at hb
  rw [if_neg (by omega)] at hb
  by_cases c2 : cp < 0x800
  · rw [if_pos c2] at hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega
  rw [if_neg c2] at hb
  by_cases c3 : cp < 0x10000
  · rw [if_pos c3] at hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega
  rw [if_neg c3] at hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] <;> omega

theorem flatMap_id_of {l : List UInt8} {f : UInt8 → List UInt8} (h : ∀ x ∈ l, f x = [x]) :
    l.flatMap f = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

/-- Escaping keeps a string UTF-8. -/
theorem utf8_printBytes {s : List UInt8} (h : Utf8 s) : Utf8 (s.flatMap printByte) := by
  obtain ⟨cps, hsc, rfl⟩ := h
  rw [List.flatMap_assoc]
  apply utf8_flatMap
  intro cp hcp
  by_cases hc : cp < 0x80
  · have e : utf8Encode cp = [cp.toUInt8] := by unfold utf8Encode; rw [if_pos hc]
    have ht : (cp.toUInt8).toNat < 0x80 := by
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    rw [e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact utf8_ascii (ascii_printByte _ ht)
  · have hs := hsc cp hcp
    unfold IsScalarValue at hs
    rw [flatMap_id_of (fun x hx => printByte_high x (utf8Encode_high cp (by omega) (by omega) x hx))]
    exact ⟨[cp], by simp [hsc cp hcp], by simp⟩

theorem utf8_printString {s : List UInt8} (h : Utf8 s) : Utf8 (printString s) := by
  show Utf8 ([0x22] ++ (s.flatMap printByte ++ [0x22]))
  exact utf8_append (utf8_ascii (by unfold Ascii; decide))
    (utf8_append (utf8_printBytes h) (utf8_ascii (by unfold Ascii; decide)))

theorem ascii_printNumber (n : DomNumber) : Ascii (printNumber n) := by
  have hm : Ascii [0x2D] := by unfold Ascii; decide
  have hn : Ascii [] := by unfold Ascii; decide
  cases n with
  | int v => exact ascii_append (ascii_ite _ hm hn) (ascii_natDigits _)
  | uint v => exact ascii_natDigits _
  | double bits =>
    show Ascii (printDouble bits)
    rw [printDouble_eq]
    exact ascii_append (ascii_ite _ hm hn)
      (ascii_ite _ (ascii_append (ascii_natDigits _) (by unfold Ascii; decide))
        (ascii_append (ascii_append (ascii_natDigits _) (by unfold Ascii; decide))
          (ascii_natDigits _)))

mutual
theorem utf8_print : (v : DomValue) → v.WellFormed → Utf8 (printValue v)
  | .null, _ => utf8_ascii (by unfold Ascii; decide)
  | .bool true, _ => utf8_ascii (by unfold Ascii; decide)
  | .bool false, _ => utf8_ascii (by unfold Ascii; decide)
  | .number n, _ => by
      simp only [printValue]; exact utf8_ascii (ascii_printNumber n)
  | .string s, h => by
      simp only [printValue]; exact utf8_printString h
  | .array [], _ => by
      simp only [printValue]; exact utf8_ascii (by unfold Ascii; decide)
  | .array (v :: vs), h => by
      have h' : v.WellFormed ∧ DomValue.WellFormedElements vs := h
      simp only [printValue]
      show Utf8 ([0x5B] ++ (printValue v ++ printMoreElements vs))
      exact utf8_append (utf8_ascii (by unfold Ascii; decide))
        (utf8_append (utf8_print v h'.1) (utf8_more_elems vs h'.2))
  | .object [], _ => by
      simp only [printValue]; exact utf8_ascii (by unfold Ascii; decide)
  | .object ((k, v) :: ms), h => by
      have h' : Utf8 k ∧ v.WellFormed ∧ DomValue.WellFormedMembers ms := h
      simp only [printValue]
      show Utf8 ([0x7B] ++ (printString k ++ ([0x3A] ++ (printValue v ++ printMoreMembers ms))))
      exact utf8_append (utf8_ascii (by unfold Ascii; decide))
        (utf8_append (utf8_printString h'.1) (utf8_append (utf8_ascii (by unfold Ascii; decide))
          (utf8_append (utf8_print v h'.2.1) (utf8_more_members ms h'.2.2))))

theorem utf8_more_elems : (vs : List DomValue) → DomValue.WellFormedElements vs →
    Utf8 (printMoreElements vs)
  | [], _ => by simp only [printMoreElements]; exact utf8_ascii (by unfold Ascii; decide)
  | v :: vs, h => by
      have h' : v.WellFormed ∧ DomValue.WellFormedElements vs := h
      simp only [printMoreElements]
      show Utf8 ([0x2C] ++ (printValue v ++ printMoreElements vs))
      exact utf8_append (utf8_ascii (by unfold Ascii; decide))
        (utf8_append (utf8_print v h'.1) (utf8_more_elems vs h'.2))

theorem utf8_more_members : (ms : List (List UInt8 × DomValue)) →
    DomValue.WellFormedMembers ms → Utf8 (printMoreMembers ms)
  | [], _ => by simp only [printMoreMembers]; exact utf8_ascii (by unfold Ascii; decide)
  | (k, v) :: ms, h => by
      have h' : Utf8 k ∧ v.WellFormed ∧ DomValue.WellFormedMembers ms := h
      simp only [printMoreMembers]
      show Utf8 ([0x2C] ++ (printString k ++ ([0x3A] ++ (printValue v ++ printMoreMembers ms))))
      exact utf8_append (utf8_ascii (by unfold Ascii; decide))
        (utf8_append (utf8_printString h'.1) (utf8_append (utf8_ascii (by unfold Ascii; decide))
          (utf8_append (utf8_print v h'.2.1) (utf8_more_members ms h'.2.2))))
end

end SimdJson.Proofs.PrintParse
