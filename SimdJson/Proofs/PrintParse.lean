import SimdJson.Proofs.PrintParse.Utf8
import SimdJson.Proofs.PrintParse.Double
import SimdJson.Exe.Headline

/-!
# Printing a value and parsing the text gives the value back

`print_parses : RoundingStatement → NearestUniqueStatement → PrintStatement`.

The text `printJson v` denotes `unDom v` (`PrintParse/Grammar.lean`), is UTF-8
(`PrintParse/Utf8.lean`), and `toDom (unDom v) = some v`: integers by the ranges of
`toDomNumber`, doubles because a finite double is the unique nearest double to its own value
(`PrintParse/Double.lean`).
-/

namespace SimdJson.Proofs.PrintParse

open SimdJson.Spec SimdJson.Format

theorem toDomNumber_unNum (hRound : RoundingStatement) (hUnique : NearestUniqueStatement)
    (n : DomNumber) (h : n.WellFormed) : toDomNumber (unNum n) = some n := by
  cases n with
  | int v =>
    have h' : -2 ^ 63 ≤ v ∧ v < 2 ^ 63 := h
    by_cases hv : v < 0
    · have e : v.natAbs ≤ 2 ^ 63 := by omega
      simp only [toDomNumber, unNum, hv, decide_true, if_true, if_pos e]
      congr 2; omega
    · have e : v.natAbs < 2 ^ 63 := by omega
      simp only [toDomNumber, unNum, hv, decide_false, Bool.false_eq_true, if_true, if_false,
        if_pos e]
      congr 2; omega
  | uint v =>
    have h' : 2 ^ 63 ≤ v ∧ v < 2 ^ 64 := h
    show (if v < 2 ^ 63 then some (DomNumber.int (v : Int))
      else if v < 2 ^ 64 then some (DomNumber.uint v) else none) = some (DomNumber.uint v)
    rw [if_neg (show ¬ v < 2 ^ 63 by omega), if_pos h'.2]
  | double bits =>
    show (decimalToBinary64 (dblSign bits) (dblMant bits) (dblExp bits)).map DomNumber.double = _
    rw [decimalToBinary64_print hRound hUnique bits h]
    rfl

mutual
theorem toDom_unDom (hRound : RoundingStatement) (hUnique : NearestUniqueStatement) :
    (v : DomValue) → v.WellFormed → toDomWith toDomNumber (unDom v) = some v
  | .null, _ => by simp only [unDom, toDomWith]
  | .bool _, _ => by simp only [unDom, toDomWith]
  | .number n, h => by
      simp only [unDom, toDomWith, toDomNumber_unNum hRound hUnique n h, Option.map_some]
  | .string _, _ => by simp only [unDom, toDomWith]
  | .array vs, h => by
      simp only [unDom, toDomWith, toDom_elems hRound hUnique vs h, Option.map_some]
  | .object ms, h => by
      simp only [unDom, toDomWith, toDom_members hRound hUnique ms h, Option.map_some]

theorem toDom_elems (hRound : RoundingStatement) (hUnique : NearestUniqueStatement) :
    (vs : List DomValue) → DomValue.WellFormedElements vs →
      toDomElements toDomNumber (unDomElems vs) = some vs
  | [], _ => by simp only [unDomElems, toDomElements]
  | v :: vs, h => by
      have h' : v.WellFormed ∧ DomValue.WellFormedElements vs := h
      simp only [unDomElems, toDomElements, toDom_unDom hRound hUnique v h'.1,
        toDom_elems hRound hUnique vs h'.2]

theorem toDom_members (hRound : RoundingStatement) (hUnique : NearestUniqueStatement) :
    (ms : List (List UInt8 × DomValue)) → DomValue.WellFormedMembers ms →
      toDomMembers toDomNumber (unDomMembers ms) = some ms
  | [], _ => by simp only [unDomMembers, toDomMembers]
  | (k, v) :: ms, h => by
      have h' : Grammar.Utf8 k ∧ v.WellFormed ∧ DomValue.WellFormedMembers ms := h
      simp only [unDomMembers, toDomMembers, toDom_unDom hRound hUnique v h'.2.1,
        toDom_members hRound hUnique ms h'.2.2]
end

theorem printJson_toList (v : DomValue) : (printJson v).data.toList = printValue v := by
  simp [printJson]

end SimdJson.Proofs.PrintParse

namespace SimdJson.Exe

open SimdJson.Spec SimdJson.Format SimdJson.Proofs.PrintParse

/-- **Printing a well-formed value gives a JSON text that denotes it**: the text is RFC 8259
    JSON (UTF-8, and derived by the grammar) for a `Json` value that `toDom` turns back into
    the value. -/
theorem print_parses (hRound : RoundingStatement) (hUnique : NearestUniqueStatement) :
    PrintStatement := by
  intro v hv
  refine ⟨unDom v, ⟨?_, ?_⟩, toDom_unDom hRound hUnique v hv⟩
  · rw [printJson_toList]; exact utf8_print v hv
  · rw [printJson_toList]; exact jsonText_print v

end SimdJson.Exe
