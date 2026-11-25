import SimdJson.Spec.Grammar

/-!
# Completeness of the parser, lexical part

Whitespace, digits, numbers and strings: each grammar piece, followed by a continuation that
cannot be mistaken for more of it, is consumed exactly by the corresponding parser function.
-/

namespace SimdJson.Proofs.Rfc.Complete

open SimdJson.Spec SimdJson.Spec.Grammar

/-! ## Whitespace -/

theorem isWhitespace_of_ws {b : UInt8} (h : b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D) :
    isWhitespace b = true := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem skipWs_ws_append {w : List UInt8} (hw : Ws w) (rest : List UInt8) :
    skipWs (w ++ rest) = skipWs rest := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    have hb := isWhitespace_of_ws (hw b (by simp))
    simp only [List.cons_append, skipWs, hb, if_true]
    exact ih (fun x hx => hw x (by simp [hx]))

theorem skipWs_cons_of_not {b : UInt8} (t : List UInt8) (hb : isWhitespace b = false) :
    skipWs (b :: t) = b :: t := by
  simp [skipWs, hb]

/-- After structural `ws c ws`: the byte `c`, then what follows the trailing whitespace. -/
theorem skipWs_structural {c : UInt8} {s : List UInt8} (hc : isWhitespace c = false)
    (h : Structural c s) (rest : List UInt8) :
    ∃ after, Ws after ∧ skipWs (s ++ rest) = c :: (after ++ rest) := by
  obtain ⟨before, after, hb, ha, rfl⟩ := h
  refine ⟨after, ha, ?_⟩
  rw [List.append_assoc, skipWs_ws_append hb, List.cons_append, skipWs_cons_of_not _ hc]

/-! ## Digits -/

theorem ofNat_digit_toNat {d : Nat} (hd : d < 10) : (UInt8.ofNat (0x30 + d)).toNat = 0x30 + d := by
  simp [UInt8.toNat_ofNat']; omega

theorem isDigit_ofNat_digit {d : Nat} (hd : d < 10) : isDigit (UInt8.ofNat (0x30 + d)) = true := by
  have h := ofNat_digit_toNat hd
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, h]
  constructor <;> simp <;> omega

theorem decimalValue_snoc (s : List UInt8) (b : UInt8) :
    decimalValue (s ++ [b]) = 10 * decimalValue s + (b.toNat - 0x30) := by
  simp [decimalValue, List.foldl_append]

theorem digits_props {s : List UInt8} {n : Nat} (h : Digits s n) :
    (∀ b ∈ s, isDigit b = true) ∧ s ≠ [] ∧ decimalValue s = n := by
  induction h with
  | single d hd =>
    refine ⟨?_, by simp, ?_⟩
    · intro b hb; rw [List.mem_singleton] at hb; subst hb; exact isDigit_ofNat_digit hd
    · simp only [decimalValue, List.foldl_cons, List.foldl_nil, ofNat_digit_toNat hd]; omega
  | snoc d _ hd ih =>
    obtain ⟨h1, _, h3⟩ := ih
    refine ⟨?_, by simp, ?_⟩
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact h1 b hb
      · exact isDigit_ofNat_digit hd
    · rw [decimalValue_snoc, h3, ofNat_digit_toNat hd]; omega

/-- `r` does not start with a digit. -/
def NoDigit (r : List UInt8) : Prop := ∀ b t, r = b :: t → isDigit b = false

theorem takeDigits_append {ds : List UInt8} (hds : ∀ b ∈ ds, isDigit b = true)
    {r : List UInt8} (hr : NoDigit r) : takeDigits (ds ++ r) = (ds, r) := by
  induction ds with
  | nil =>
    cases r with
    | nil => rfl
    | cons b t => simp [takeDigits, hr b t rfl]
  | cons b t ih =>
    have hb := hds b (by simp)
    simp only [List.cons_append, takeDigits, hb, if_true]
    rw [ih (fun x hx => hds x (by simp [hx]))]

/-! ## Numbers -/

/-- What may follow a number: nothing that could continue it. -/
def NumFollow (r : List UInt8) : Prop :=
  ∀ b t, r = b :: t → isDigit b = false ∧ b ≠ 0x2E ∧ b ≠ 0x65 ∧ b ≠ 0x45

/-- What may follow a fraction part: no digit and no `.`. -/
def FracFollow (r : List UInt8) : Prop := ∀ b t, r = b :: t → isDigit b = false ∧ b ≠ 0x2E

theorem digit_ne {b : UInt8} (h : isDigit b = true) :
    b ≠ 0x2E ∧ b ≠ 0x65 ∧ b ≠ 0x45 ∧ b ≠ 0x2D ∧ b ≠ 0x2B := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro he <;> subst he <;> simp at h

theorem exp_cases {exp : List UInt8} {e : Int} {hasExp : Bool} (h : Exp exp e hasExp)
    {rest : List UInt8} (hr : NumFollow rest) :
    parseExponent (exp ++ rest) = some (e, rest) ∧ startsExponent (exp ++ rest) = hasExp ∧
      FracFollow (exp ++ rest) := by
  cases h with
  | absent =>
    refine ⟨?_, ?_, fun b t h => ⟨(hr b t h).1, (hr b t h).2.1⟩⟩
    · cases rest with
      | nil => rfl
      | cons b t =>
        obtain ⟨_, _, h1, h2⟩ := hr b t rfl
        simp [parseExponent, h1, h2]
    · cases rest with
      | nil => rfl
      | cons b t =>
        obtain ⟨_, _, h1, h2⟩ := hr b t rfl
        simp [startsExponent, h1, h2]
  | unsigned he hd =>
    rename_i ee digits n
    obtain ⟨hd1, hd2, hd3⟩ := digits_props hd
    obtain ⟨d0, ds, rfl⟩ := List.exists_cons_of_ne_nil hd2
    have hd0 := digit_ne (hd1 d0 (by simp))
    have ht := takeDigits_append hd1 (r := rest) (fun b t h => (hr b t h).1)
    refine ⟨?_, ?_, ?_⟩
    · have he' : (ee == 0x65 || ee == 0x45) = true := by rcases he with rfl | rfl <;> rfl
      simp only [List.cons_append, parseExponent, he', if_true]
      simp only [List.cons_append] at ht
      simp [hd0.2.2.2.1, hd0.2.2.2.2, ht, hd3]
    · rcases he with rfl | rfl <;> rfl
    · intro b t h; simp at h; obtain ⟨rfl, -⟩ := h; rcases he with rfl | rfl <;> decide
  | plus he hd =>
    rename_i ee digits n
    obtain ⟨hd1, hd2, hd3⟩ := digits_props hd
    have ht := takeDigits_append hd1 (r := rest) (fun b t h => (hr b t h).1)
    refine ⟨?_, ?_, ?_⟩
    · have he' : (ee == 0x65 || ee == 0x45) = true := by rcases he with rfl | rfl <;> rfl
      simp only [List.cons_append, parseExponent, he', if_true]
      have hne := List.isEmpty_eq_false_iff.mpr hd2
      simp [ht, hd3, hne]
    · rcases he with rfl | rfl <;> rfl
    · intro b t h; simp at h; obtain ⟨rfl, -⟩ := h; rcases he with rfl | rfl <;> decide
  | minus he hd =>
    rename_i ee digits n
    obtain ⟨hd1, hd2, hd3⟩ := digits_props hd
    have ht := takeDigits_append hd1 (r := rest) (fun b t h => (hr b t h).1)
    refine ⟨?_, ?_, ?_⟩
    · have he' : (ee == 0x65 || ee == 0x45) = true := by rcases he with rfl | rfl <;> rfl
      simp only [List.cons_append, parseExponent, he', if_true]
      have hne := List.isEmpty_eq_false_iff.mpr hd2
      simp [ht, hd3, hne]
    · rcases he with rfl | rfl <;> rfl
    · intro b t h; simp at h; obtain ⟨rfl, -⟩ := h; rcases he with rfl | rfl <;> decide

theorem frac_cases {frac fracDigits : List UInt8} (h : Frac frac fracDigits)
    {r : List UInt8} (hr : FracFollow r) :
    parseFraction (frac ++ r) = some (fracDigits, r) ∧ NoDigit (frac ++ r) ∧
      (∀ b ∈ fracDigits, isDigit b = true) ∧ (frac = [] ↔ fracDigits = []) := by
  cases h with
  | absent =>
    refine ⟨?_, fun b t h => (hr b t h).1, by simp, by simp⟩
    cases r with
    | nil => rfl
    | cons b t =>
      obtain ⟨_, h1⟩ := hr b t rfl
      simp [parseFraction, h1]
  | present hd =>
    obtain ⟨hd1, hd2, _⟩ := digits_props hd
    have ht := takeDigits_append hd1 (r := r) (fun b t h => (hr b t h).1)
    refine ⟨?_, ?_, hd1, by simp [hd2]⟩
    · have hne := List.isEmpty_eq_false_iff.mpr hd2
      simp [parseFraction, ht, hne]
    · intro b t h; simp at h; obtain ⟨rfl, -⟩ := h; decide

theorem number_ok {text : List UInt8} {n : JsonNumber} (h : Number text n)
    {rest : List UInt8} (hr : NumFollow rest) :
    parseNumber (text ++ rest) = some (n, rest) ∧ text ≠ [] ∧
      (∃ b t, text = b :: t ∧ (b = 0x2D ∨ isDigit b = true)) := by
  cases h with
  | mk hmin hint hfrac hexp hmant =>
    rename_i minus int frac exp fracDigits negative hasExp mantissa e
    obtain ⟨hE1, hE2, hE3⟩ := exp_cases hexp hr
    obtain ⟨hF1, hF2, hF3, _⟩ := frac_cases hfrac hE3
    obtain ⟨⟨m, hm⟩, hlead⟩ := hint
    obtain ⟨hI1, hI2, _⟩ := digits_props hm
    have hT := takeDigits_append hI1 hF2
    obtain ⟨i0, is, rfl⟩ := List.exists_cons_of_ne_nil hI2
    have hi0 := digit_ne (hI1 i0 (by simp))
    have hlz : (i0 == 0x30 && !is.isEmpty) = false := by
      rcases hlead with h | h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
      · simp at h; simp [h]
    obtain ⟨_, _, hM⟩ := digits_props hmant
    simp only [List.append_assoc, List.cons_append] at hT hmant hM ⊢
    cases hmin with
    | absent =>
      refine ⟨?_, by simp, ⟨i0, _, rfl, Or.inr (hI1 i0 (by simp))⟩⟩
      have h2 : (i0 == 0x2d) = false := by simpa using hi0.2.2.2.1
      simp only [parseNumber, List.nil_append, List.cons_append, h2, Bool.false_eq_true, if_false, hT, hlz,
        hF1, hE1, hE2, hM]
    | present =>
      refine ⟨?_, by simp, ⟨_, _, rfl, Or.inl rfl⟩⟩
      simp only [parseNumber, List.cons_append, List.nil_append,
        show ((0x2D : UInt8) == 0x2d) = true from rfl, if_true, hT, hlz, Bool.false_eq_true,
        if_false, hF1, hE1, hE2, hM]

/-! ## Strings -/

theorem hexDigit_of {b : UInt8} {v : Nat} (h : HexDigit b v) : hexDigit b = some v := by
  unfold hexDigit
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · simp [h1, h2]
  · have : ¬ (b ≤ 0x39) := by
      simp only [UInt8.le_iff_toNat_le] at h1 ⊢; simp at h1 ⊢; omega
    simp [h1, h2, this]
  · have : ¬ (b ≤ 0x39) := by
      simp only [UInt8.le_iff_toNat_le] at h1 ⊢; simp at h1 ⊢; omega
    have : ¬ (b ≤ 0x46) := by
      simp only [UInt8.le_iff_toNat_le] at h1 ⊢; simp at h1 ⊢; omega
    simp [h1, h2, *]

theorem hex4_of {hex : List UInt8} {cp : Nat} (h : Hex4 hex cp) :
    ∃ a b c d, hex = [a, b, c, d] ∧ hex4 a b c d = some cp := by
  cases h with
  | mk ha hb hc hd =>
    exact ⟨_, _, _, _, rfl, by simp [hex4, hexDigit_of ha, hexDigit_of hb, hexDigit_of hc,
      hexDigit_of hd]⟩

theorem chars_ok {body content : List UInt8} (h : Chars body content) (rest : List UInt8) :
    parseStringBody (body ++ 0x22 :: rest) = some (content, rest) := by
  induction h with
  | nil => rw [parseStringBody.eq_def]; simp
  | unescaped b h1 h2 h3 _ ih =>
    have h1' : ¬ b < 0x20 := by
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at h1 ⊢; omega
    rw [parseStringBody.eq_def]; simp [ h2, h1', h3, ih, prependDecoded]
  | escape he _ ih =>
    cases he <;> (rw [parseStringBody.eq_def]; simp [simpleEscape, ih, prependDecoded])
  | @unicode s t hex cp hh hcp _ ih =>
    obtain ⟨a, b, c, d, rfl, hx⟩ := hex4_of hh
    have hc : (decide (cp < 0xD800) || decide (0xE000 ≤ cp)) = true := by
      rcases hcp with h | h <;> simp [h]
    rw [parseStringBody.eq_def]; simp [ hx, hc, ih, prependDecoded]
  | @surrogatePair s t hexHigh hexLow high low hh h1 h2 hl h3 h4 _ ih =>
    obtain ⟨a, b, c, d, rfl, hx⟩ := hex4_of hh
    obtain ⟨a', b', c', d', rfl, hy⟩ := hex4_of hl
    have hc : (decide (high < 0xD800) || decide (0xE000 ≤ high)) = false := by
      simp; omega
    have hc2 : ¬ (0xDC00 ≤ high) := by omega
    rw [parseStringBody.eq_def]; simp [ hx, hy, hc, hc2, h3, h4, ih, prependDecoded]

theorem str_ok {s content : List UInt8} (h : Str s content) (rest : List UInt8) :
    ∃ body, s ++ rest = 0x22 :: (body ++ 0x22 :: rest) ∧
      parseStringBody (body ++ 0x22 :: rest) = some (content, rest) := by
  cases h with
  | mk hc => exact ⟨_, by simp, chars_ok hc rest⟩

end SimdJson.Proofs.Rfc.Complete
