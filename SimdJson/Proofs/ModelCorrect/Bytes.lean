import SimdJson.Proofs.ModelCorrect.Strings

/-!
# Reading the input: the model's absolute-position accessors as list suffixes
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2

theorem drop_eq_cons_lt {L t : List UInt8} {p : Nat} {b : UInt8} (h : L.drop p = b :: t) :
    p < L.length := by
  have := congrArg List.length h
  simp at this; omega

theorem drop_append_eq {L x r : List UInt8} {p : Nat} (h : L.drop p = x ++ r) :
    L.drop (p + x.length) = r := by
  rw [← List.drop_drop, h, List.drop_left]

theorem drop_succ_of_cons {L t : List UInt8} {p : Nat} {b : UInt8} (h : L.drop p = b :: t) :
    L.drop (p + 1) = t := by
  have := drop_append_eq (x := [b]) (r := t) (by simpa using h)
  simpa using this

theorem byte_of_drop (inp : Input) {p : Nat} {b : UInt8} {t : List UInt8}
    (h : inp.bytes.toList.drop p = b :: t) : byte inp p = b := by
  have h1 : inp.bytes.toList[p]? = some b := by
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  simp only [byte]
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h1]
  rfl

theorem extract_toList (inp : Input) (i j : Nat) :
    (inp.bytes.extract i j).toList = (inp.bytes.toList.drop i).take (j - i) :=
  Array.toList_extract

theorem extract_of_drop (inp : Input) {p : Nat} {c r : List UInt8}
    (h : inp.bytes.toList.drop p = c ++ r) :
    (inp.bytes.extract p (p + c.length)).toList = c := by
  rw [extract_toList, h, show p + c.length - p = c.length by omega, List.take_left]

/-! ## `firstBackslash` -/

theorem fb_ge_size (inp : Input) {i : Nat} (h : inp.bytes.size ≤ i) :
    firstBackslash inp i = inp.bytes.size := by
  simp [firstBackslash, show inp.bytes.size - i = 0 by omega]

theorem fb_step (inp : Input) {i : Nat} (h : i < inp.bytes.size) :
    firstBackslash inp i = if byte inp i == 0x5c then i else firstBackslash inp (i + 1) := by
  simp only [firstBackslash]
  rw [show inp.bytes.size - i = (inp.bytes.size - (i + 1)) + 1 by omega, List.range_succ_eq_map,
    List.find?_cons]
  simp only [Nat.add_zero, List.find?_map]
  by_cases hb : byte inp i = 0x5c
  · simp [hb]
  · have : ((fun d => byte inp (i + d) == 0x5c) ∘ Nat.succ) = (fun d => byte inp (i + 1 + d) == 0x5c) := by
      funext d; simp only [Function.comp, Nat.succ_eq_add_one]; rw [Nat.add_assoc, Nat.add_comm 1 d]
    rw [this]
    have hb' : (byte inp i == 0x5c) = false := by simpa using hb
    rw [hb']
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (List.range (inp.bytes.size - (i + 1))).find? (fun d => byte inp (i + 1 + d) == 0x5c) with
    | none => rfl
    | some d => simp only [Option.map_some, Nat.succ_eq_add_one]; omega

theorem fb_hit (inp : Input) {i : Nat} {r : List UInt8} (h : inp.bytes.toList.drop i = 0x5c :: r) :
    firstBackslash inp i = i := by
  have hi := drop_eq_cons_lt h
  simp only [Array.length_toList] at hi
  rw [fb_step inp hi, byte_of_drop inp h]; rfl

theorem fb_skip (inp : Input) : ∀ (x : List UInt8) {i : Nat} {r : List UInt8},
    inp.bytes.toList.drop i = x ++ r → (∀ c ∈ x, c ≠ 0x5c) →
    firstBackslash inp i = firstBackslash inp (i + x.length)
  | [], _, _, _, _ => rfl
  | b :: x, i, r, h, hx => by
    have hi := drop_eq_cons_lt (t := x ++ r) h
    simp only [Array.length_toList] at hi
    have hb : b ≠ 0x5c := hx b (by simp)
    rw [fb_step inp hi, byte_of_drop inp (t := x ++ r) h]
    simp only [beq_iff_eq, hb, ↓reduceIte]
    rw [fb_skip inp x (drop_succ_of_cons (t := x ++ r) h) (fun c hc => hx c (by simp [hc]))]
    simp only [List.length_cons]; congr 1; omega

/-- `firstBackslash` at `i` is `i` plus the length of the backslash-free prefix. -/
theorem fb_le (inp : Input) : ∀ (n i : Nat), inp.bytes.size - i ≤ n → i ≤ inp.bytes.size →
    i ≤ firstBackslash inp i ∧ firstBackslash inp i ≤ inp.bytes.size
  | 0, i, h1, h2 => by rw [fb_ge_size inp (by omega)]; omega
  | n + 1, i, h1, h2 => by
    by_cases hi : i < inp.bytes.size
    · rw [fb_step inp hi]
      split
      · omega
      · have := fb_le inp n (i + 1) (by omega) (by omega); omega
    · rw [fb_ge_size inp (by omega)]; omega

/-! ## Scalars -/

theorem numberRun_eq (inp : Input) : ∀ (fuel p : Nat), inp.bytes.size - p ≤ fuel →
    numberRun inp fuel p = (inp.bytes.toList.drop p).takeWhile isNumberChar
  | 0, p, h => by
    simp only [numberRun]
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | fuel + 1, p, h => by
    simp only [numberRun]
    by_cases hp : p < inp.bytes.size
    · have hd : inp.bytes.toList.drop p = inp.bytes.toList[p]'(by simpa using hp) ::
          inp.bytes.toList.drop (p + 1) := by
        rw [List.drop_eq_getElem_cons]
      rw [hd, byte_of_drop inp hd]
      by_cases hn : isNumberChar inp.bytes.toList[p] = true
      · rw [List.takeWhile_cons_of_pos hn, if_pos (by simpa [hp] using hn),
          numberRun_eq inp fuel (p + 1) (by omega)]
      · rw [List.takeWhile_cons_of_neg hn, if_neg (by simpa using fun _ => hn)]
    · simp only [hp, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl

theorem spells_iff (inp : Input) (p : Nat) (lit : List UInt8) (hlit : lit ≠ []) :
    spells inp p lit = true ↔ ∃ r, inp.bytes.toList.drop p = lit ++ r := by
  simp only [spells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨inp.bytes.toList.drop (p + lit.length), ?_⟩
    conv => lhs; rw [← List.take_append_drop lit.length (inp.bytes.toList.drop p)]
    rw [List.drop_drop]
    congr 1
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have := hall i h2
      have hd : inp.bytes.toList.drop (p + i) = inp.bytes.toList[p + i]'(by simp; omega) ::
          inp.bytes.toList.drop (p + i + 1) := by rw [List.drop_eq_getElem_cons]
      rw [byte_of_drop inp hd] at this
      simp only [List.getElem_take, List.getElem_drop]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
  · rintro ⟨r, h⟩
    have hl := congrArg List.length h
    simp only [List.length_drop, Array.length_toList, List.length_append] at hl
    have : 0 < lit.length := List.length_pos_iff.mpr hlit
    refine ⟨by omega, fun i hi => ?_⟩
    have hd : inp.bytes.toList.drop (p + i) = lit[i] :: (lit.drop (i + 1) ++ r) := by
      rw [← List.drop_drop, h, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons hi,
        List.cons_append]
    rw [byte_of_drop inp hd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

end SimdJson.Proofs.ModelCorrect
