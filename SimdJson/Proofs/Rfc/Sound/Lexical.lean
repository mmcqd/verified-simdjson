import SimdJson.Spec.Grammar
-- Imported so that the auxiliary lemmas Lean generates on demand for the parser's `match`es
-- exist once: generated here and there independently, the two modules could not be imported
-- together ("environment already contains …").
import SimdJson.Proofs.Rfc.Complete

/-!
# Grammar soundness: the lexical parser functions

For each lexical function of the reference parser (`Spec/Json.lean`): if it succeeds on `s`, the
consumed prefix of `s` derives, in the grammar of `Spec/Grammar.lean`, the value it returned.
-/

namespace SimdJson.Proofs.Rfc.Sound

open SimdJson.Spec SimdJson.Spec.Grammar

/-! ## Whitespace -/

theorem ws_nil : Ws [] := by intro b hb; cases hb

theorem ws_cons {b : UInt8} {s : List UInt8} (hb : isWhitespace b = true) (hs : Ws s) :
    Ws (b :: s) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · simp only [isWhitespace, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((h | h) | h) | h <;> simp [h]
  · exact hs x hx

theorem skipWs_split (s : List UInt8) : ∃ ws, Ws ws ∧ s = ws ++ skipWs s := by
  induction s with
  | nil => exact ⟨[], ws_nil, rfl⟩
  | cons b t ih =>
    obtain ⟨ws, hws, ht⟩ := ih
    by_cases hb : isWhitespace b = true
    · refine ⟨b :: ws, ws_cons hb hws, ?_⟩
      simp only [skipWs, hb, ite_true, List.cons_append]
      exact congrArg _ ht
    · refine ⟨[], ws_nil, ?_⟩
      simp [skipWs, hb]

/-- What `skipWs` stops at, as a structural character with whitespace before it. -/
theorem skipWs_cons {s r : List UInt8} {c : UInt8} (h : skipWs s = c :: r) :
    ∃ ws, Ws ws ∧ s = ws ++ c :: r := by
  obtain ⟨ws, hws, hs⟩ := skipWs_split s
  exact ⟨ws, hws, by rw [hs, h]⟩

/-! ## Digits -/

theorem digit_of_isDigit {d : UInt8} (h : isDigit d = true) :
    d.toNat - 0x30 < 10 ∧ UInt8.ofNat (0x30 + (d.toNat - 0x30)) = d := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  have h1 : (0x30 : UInt8).toNat = 0x30 := rfl
  have h2 : (0x39 : UInt8).toNat = 0x39 := rfl
  rw [h1, h2] at h
  refine ⟨by omega, ?_⟩
  apply UInt8.toNat_inj.mp
  show (0x30 + (d.toNat - 0x30)) % 256 = d.toNat
  have := d.toNat_lt
  omega

theorem takeDigits_spec (s : List UInt8) :
    s = (takeDigits s).1 ++ (takeDigits s).2 ∧ ∀ d ∈ (takeDigits s).1, isDigit d = true := by
  induction s with
  | nil => simp [takeDigits]
  | cons b t ih =>
    by_cases hb : isDigit b = true
    · simp only [takeDigits, hb, ite_true, List.cons_append, List.mem_cons]
      refine ⟨congrArg _ ih.1, ?_⟩
      rintro d (rfl | hd)
      · exact hb
      · exact ih.2 d hd
    · simp [takeDigits, hb]

theorem digits_append {p : List UInt8} {n : Nat} (hp : Digits p n) :
    ∀ ds : List UInt8, (∀ d ∈ ds, isDigit d = true) →
      Digits (p ++ ds) (ds.foldl (fun acc d => 10 * acc + (d.toNat - 0x30)) n) := by
  intro ds
  induction ds generalizing p n with
  | nil => intro _; simpa using hp
  | cons d ds ih =>
    intro hds
    obtain ⟨hlt, heq⟩ := digit_of_isDigit (hds d (List.mem_cons_self ..))
    have h1 : Digits (p ++ [d]) (10 * n + (d.toNat - 0x30)) := by
      have := Digits.snoc (d.toNat - 0x30) hp hlt
      rwa [heq] at this
    have := ih h1 (fun x hx => hds x (List.mem_cons_of_mem _ hx))
    simpa using this

theorem digits_decimalValue {ds : List UInt8} (hne : ds ≠ []) (h : ∀ d ∈ ds, isDigit d = true) :
    Digits ds (decimalValue ds) := by
  match ds, hne with
  | d :: ds, _ =>
    obtain ⟨hlt, heq⟩ := digit_of_isDigit (h d (List.mem_cons_self ..))
    have h1 : Digits [d] (d.toNat - 0x30) := by
      have := Digits.single _ hlt
      rwa [heq] at this
    have := digits_append h1 ds (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [decimalValue] using this

/-! ## Numbers -/

theorem digits_ne_nil {s : List UInt8} {n : Nat} (h : Digits s n) : s ≠ [] := by
  cases h <;> simp

/-- The common shape "take digits; fail if there are none". -/
theorem takeDigits_some {α : Type} (rest : List UInt8) (f : List UInt8 → α) {x : α}
    {r : List UInt8}
    (h : (match takeDigits rest with
          | (digits, remaining) => if digits.isEmpty then none else some (f digits, remaining)) =
        some (x, r)) :
    ∃ ds, rest = ds ++ r ∧ Digits ds (decimalValue ds) ∧ (∀ d ∈ ds, isDigit d = true) ∧
      x = f ds := by
  obtain ⟨hs, hd⟩ := takeDigits_spec rest
  revert hs hd h
  generalize takeDigits rest = p
  obtain ⟨p1, p2⟩ := p
  intro h hs hd
  rcases p1 with _ | ⟨d, ds⟩
  · simp at h
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨d :: ds, hs, digits_decimalValue (by simp) hd, hd, rfl⟩

theorem parseFraction_spec {s fd r : List UInt8} (h : parseFraction s = some (fd, r)) :
    ∃ frac, s = frac ++ r ∧ Frac frac fd ∧ ∀ d ∈ fd, isDigit d = true := by
  rcases s with _ | ⟨b, rest⟩
  · simp only [parseFraction, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .absent, by simp⟩
  · by_cases hb : (b == 0x2e) = true
    · have hb' : b = 0x2e := by simpa using hb
      subst hb'
      obtain ⟨ds, hs, hD, hd, rfl⟩ := takeDigits_some rest (fun ds => ds) h
      exact ⟨0x2e :: fd, by simp [hs], .present hD, hd⟩
    · simp only [parseFraction, hb, Bool.false_eq_true, ite_false, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, .absent, by simp⟩

/-- The digits of an exponent, after its sign. -/
def expTail (neg : Bool) (rest : List UInt8) : Option (Int × List UInt8) :=
  let (digits, remaining) := takeDigits rest
  if digits.isEmpty then none
  else some (if neg then -(decimalValue digits : Int) else decimalValue digits, remaining)

theorem expTail_spec {neg : Bool} {rest r : List UInt8} {e : Int}
    (h : expTail neg rest = some (e, r)) :
    ∃ ds, rest = ds ++ r ∧ Digits ds (decimalValue ds) ∧
      e = (if neg then -(decimalValue ds : Int) else decimalValue ds) := by
  obtain ⟨ds, hs, hD, -, he⟩ :=
    takeDigits_some rest (fun ds => if neg then -(decimalValue ds : Int) else decimalValue ds) h
  exact ⟨ds, hs, hD, he⟩

theorem parseExponent_spec {s r : List UInt8} {e : Int} (h : parseExponent s = some (e, r)) :
    ∃ exp, s = exp ++ r ∧ Exp exp e (startsExponent s) := by
  rcases s with _ | ⟨b, rest⟩
  · simp only [parseExponent, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, .absent⟩
  by_cases hb : (b == 0x65 || b == 0x45) = true
  · have hst : startsExponent (b :: rest) = true := hb
    rw [hst]
    have hE : b = 0x65 ∨ b = 0x45 := by simpa using hb
    rcases rest with _ | ⟨c, rest'⟩
    · have h' : expTail false [] = some (e, r) := by
        rw [← h]; simp only [parseExponent, hb, ite_true]; rfl
      obtain ⟨ds, hs, hD, rfl⟩ := expTail_spec h'
      exact absurd (List.append_eq_nil_iff.mp hs.symm).1 (digits_ne_nil hD)
    by_cases hm : c = 0x2d
    · subst hm
      have h' : expTail true rest' = some (e, r) := by
        rw [← h]; simp only [parseExponent, hb, ite_true]; rfl
      obtain ⟨ds, hs, hD, rfl⟩ := expTail_spec h'
      exact ⟨b :: 0x2d :: ds, by simp [hs], by simpa using Exp.minus hE hD⟩
    by_cases hp : c = 0x2b
    · subst hp
      have h' : expTail false rest' = some (e, r) := by
        rw [← h]; simp only [parseExponent, hb, ite_true]; rfl
      obtain ⟨ds, hs, hD, rfl⟩ := expTail_spec h'
      exact ⟨b :: 0x2b :: ds, by simp [hs], by simpa using Exp.plus hE hD⟩
    · have h' : expTail false (c :: rest') = some (e, r) := by
        rw [← h]
        have hm' : (c == 0x2d) = false := by simpa using hm
        have hp' : (c == 0x2b) = false := by simpa using hp
        simp only [parseExponent, hb, ite_true, hm', hp', Bool.false_eq_true, ite_false]; rfl
      obtain ⟨ds, hs, hD, rfl⟩ := expTail_spec h'
      exact ⟨b :: ds, by simp [hs], by simpa using Exp.unsigned hE hD⟩
  · simp only [parseExponent, hb, Bool.false_eq_true, ite_false, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hst : startsExponent (b :: rest) = false := by simpa [startsExponent] using hb
    rw [hst]
    exact ⟨[], rfl, .absent⟩

/-- `parseNumber` after the optional minus sign. -/
def numTail (negative : Bool) (s : List UInt8) : Option (JsonNumber × List UInt8) :=
  let (intDigits, s) := takeDigits s
  match intDigits with
  | [] => none
  | first :: more =>
    if first == 0x30 && !more.isEmpty then none
    else
      match parseFraction s with
      | none => none
      | some (fracDigits, s) =>
        match parseExponent s with
        | none => none
        | some (exponent, rest) =>
          some ({ negative
                  mantissa := decimalValue (intDigits ++ fracDigits)
                  exponent := exponent - fracDigits.length
                  integral := fracDigits.isEmpty && !startsExponent s }, rest)

theorem numTail_spec {neg : Bool} {minus s1 r : List UInt8} {n : JsonNumber}
    (hM : Minus minus neg) (h : numTail neg s1 = some (n, r)) :
    ∃ num, minus ++ s1 = num ++ r ∧ Number num n := by
  unfold numTail at h
  obtain ⟨hs1, hd1⟩ := takeDigits_spec s1
  revert hs1 hd1 h
  generalize takeDigits s1 = p
  obtain ⟨int, s2⟩ := p
  intro h hs1 hd1
  simp only at h hs1 hd1
  rcases int with _ | ⟨first, more⟩
  · simp at h
  simp only at h
  by_cases hz : (first == 0x30 && !more.isEmpty) = true
  · simp [hz] at h
  simp only [hz, Bool.false_eq_true, ite_false] at h
  have hI : IntPart (first :: more) := by
    refine ⟨⟨_, digits_decimalValue (by simp) hd1⟩, ?_⟩
    by_cases hf : first = 0x30
    · left
      subst hf
      have : more.isEmpty = true := by simpa using hz
      simp [List.isEmpty_iff.mp this]
    · right
      simp [hf]
  generalize hF : parseFraction s2 = fr at h
  rcases fr with _ | ⟨fd, s3⟩
  · simp at h
  simp only at h
  obtain ⟨frac, hs2, hFr, hfd⟩ := parseFraction_spec hF
  generalize hX : parseExponent s3 = ex at h
  rcases ex with _ | ⟨e, rest⟩
  · simp at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨exp, hs3, hEx⟩ := parseExponent_spec hX
  have hD : Digits ((first :: more) ++ fd) (decimalValue ((first :: more) ++ fd)) := by
    apply digits_decimalValue (by simp)
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hd1 d hd
    · exact hfd d hd
  refine ⟨minus ++ (first :: more) ++ frac ++ exp, ?_, Number.mk hM hI hFr hEx hD⟩
  rw [hs1, hs2, hs3]
  simp

theorem parseNumber_spec {s r : List UInt8} {n : JsonNumber} (h : parseNumber s = some (n, r)) :
    ∃ num, s = num ++ r ∧ Number num n := by
  rcases s with _ | ⟨b, rest⟩
  · exact numTail_spec .absent h
  by_cases hb : b = 0x2d
  · subst hb
    exact numTail_spec .present h
  · have hb' : (b == 0x2d) = false := by simpa using hb
    have h' : numTail false (b :: rest) = some (n, r) := by
      rw [← h]; simp only [parseNumber, hb', Bool.false_eq_true, ite_false]; rfl
    exact numTail_spec .absent h'

/-! ## Strings -/

theorem hexDigit_spec {b : UInt8} {v : Nat} (h : hexDigit b = some v) : HexDigit b v := by
  unfold hexDigit at h
  unfold HexDigit
  by_cases h1 : (0x30 ≤ b && b ≤ 0x39) = true
  · simp only [h1, ite_true, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact .inl ⟨h1.1, h1.2, h.symm⟩
  simp only [h1, Bool.false_eq_true, ite_false] at h
  by_cases h2 : (0x41 ≤ b && b ≤ 0x46) = true
  · simp only [h2, ite_true, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact .inr (.inl ⟨h2.1, h2.2, h.symm⟩)
  simp only [h2, Bool.false_eq_true, ite_false] at h
  by_cases h3 : (0x61 ≤ b && b ≤ 0x66) = true
  · simp only [h3, ite_true, Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact .inr (.inr ⟨h3.1, h3.2, h.symm⟩)
  simp [h3] at h

theorem hex4_spec {a b c d : UInt8} {v : Nat} (h : hex4 a b c d = some v) :
    Hex4 [a, b, c, d] v := by
  unfold hex4 at h
  generalize ha : hexDigit a = oa at h
  generalize hb : hexDigit b = ob at h
  generalize hc : hexDigit c = oc at h
  generalize hd : hexDigit d = od at h
  rcases oa with _ | w <;> rcases ob with _ | x <;> rcases oc with _ | y <;>
    rcases od with _ | z <;> simp at h
  subst h
  exact Hex4.mk (hexDigit_spec ha) (hexDigit_spec hb) (hexDigit_spec hc) (hexDigit_spec hd)

theorem simpleEscape_spec {x c : UInt8} (h : simpleEscape x = some c) : Escape x c := by
  unfold simpleEscape at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (rename_i hx; simp only [beq_iff_eq] at hx; subst hx
       simp only [Option.some.injEq] at h; subst h; constructor)

theorem prependDecoded_some {d c r : List UInt8} {o : Option (List UInt8 × List UInt8)}
    (h : prependDecoded d o = some (c, r)) : ∃ t, o = some (t, r) ∧ c = d ++ t := by
  cases o with
  | none => cases h
  | some p =>
    obtain ⟨t, r'⟩ := p
    simp only [prependDecoded, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨t, by rw [h.2], h.1.symm⟩

/-- A string body: what `parseStringBody` consumed before the closing quote derives its content
    by `Chars`. -/
theorem parseStringBody_spec : ∀ {s c r : List UInt8}, parseStringBody s = some (c, r) →
    ∃ body, s = body ++ 0x22 :: r ∧ Chars body c := by
  intro s c r h
  fun_induction parseStringBody s generalizing c r with
  | case1 => cases h
  | case2 b rest hq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [beq_iff_eq] at hq
    exact ⟨[], by simp [hq], .nil⟩
  | case3 => cases h
  | case4 b rest hq hc hs ih =>
    obtain ⟨t, ht, rfl⟩ := prependDecoded_some h
    obtain ⟨body, hb, hch⟩ := ih ht
    refine ⟨b :: body, by simp [hb], ?_⟩
    simp only [beq_iff_eq] at hq
    simp only [bne_iff_ne, ne_eq] at hs
    have hc' : (0x20 : UInt8) ≤ b := by
      rw [UInt8.le_iff_toNat_le]; rw [UInt8.lt_iff_toNat_lt] at hc; exact Nat.le_of_not_lt hc
    exact Chars.unescaped b hc' hq hs hch
  | case5 => cases h
  | case6 => cases h
  | case7 b hq hc hs x rest hx c' hse ih =>
    obtain ⟨t, ht, rfl⟩ := prependDecoded_some h
    obtain ⟨body, hb, hch⟩ := ih ht
    have hs' : b = 0x5c := by simpa using hs
    subst hs'
    exact ⟨0x5c :: x :: body, by simp [hb], .escape (simpleEscape_spec hse) hch⟩
  | case8 => cases h
  | case9 b hq hc hs x hx h1 h2 h3 h4 afterHex unit hh hu ih =>
    obtain ⟨t, ht, rfl⟩ := prependDecoded_some h
    obtain ⟨body, hb, hch⟩ := ih ht
    have hs' : b = 0x5c := by simpa using hs
    have hx' : x = 0x75 := by simpa using hx
    subst hs' hx'
    exact ⟨0x5c :: 0x75 :: ([h1, h2, h3, h4] ++ body), by simp [hb],
      .unicode (hex4_spec hh) (by simpa using hu) hch⟩
  | case10 => cases h
  | case11 => cases h
  | case12 b hq hc hs x hx h1 h2 h3 h4 high hh hu1 hu2 bs u l1 l2 l3 l4 afterPair hbu low hl
      hlr ih =>
    -- (`rfl` here, or `subst` on the equation, exceeds the recursion depth; `subst c` does not)
    obtain ⟨t, ht, hct⟩ := prependDecoded_some h
    subst c
    obtain ⟨body, hb, hch⟩ := ih ht
    have hs' : b = 0x5c := by simpa using hs
    have hx' : x = 0x75 := by simpa using hx
    have hbu' : bs = 0x5c ∧ u = 0x75 := by simpa using hbu
    obtain ⟨rfl, rfl⟩ := hbu'
    subst hs' hx'
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hu1
    simp only [Nat.not_le] at hu2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlr
    exact ⟨0x5c :: 0x75 :: ([h1, h2, h3, h4] ++ 0x5c :: 0x75 :: ([l1, l2, l3, l4] ++ body)),
      by simp [hb],
      .surrogatePair (hex4_spec hh) hu1.1 hu2 (hex4_spec hl) hlr.1 hlr.2 hch⟩
  | case13 => cases h
  | case14 => cases h
  | case15 => cases h
  | case16 => cases h

end SimdJson.Proofs.Rfc.Sound
