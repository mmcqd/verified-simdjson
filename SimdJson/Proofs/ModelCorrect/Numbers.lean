import SimdJson.Proofs.ModelCorrect.Bytes

/-!
# Numbers: the model's `numberAt` against the specification's `parseNumber`
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- `t` does not start with a number character. -/
def NoNumHead (t : List UInt8) : Prop := ∀ b t', t = b :: t' → isNumberChar b = false

theorem isNumberChar_of_isDigit {b : UInt8} (h : isDigit b = true) : isNumberChar b = true := by
  simp [isNumberChar, h]

theorem takeDigits_eq (l : List UInt8) : (takeDigits l).1 ++ (takeDigits l).2 = l := by
  induction l with
  | nil => rfl
  | cons b t ih => simp only [takeDigits]; split <;> simp [ih]

theorem takeDigits_digits (l : List UInt8) : ∀ x ∈ (takeDigits l).1, isDigit x = true := by
  induction l with
  | nil => simp [takeDigits]
  | cons b t ih =>
    simp only [takeDigits]; split
    · rename_i hb; intro x hx; simp at hx; rcases hx with rfl | hx; exact hb; exact ih x hx
    · simp

theorem takeDigits_append (l t : List UInt8) (ht : NoNumHead t) :
    takeDigits (l ++ t) = ((takeDigits l).1, (takeDigits l).2 ++ t) := by
  induction l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := ht b t' rfl
      have hd : isDigit b = false := by
        cases h : isDigit b; rfl; simp [isNumberChar_of_isDigit h] at this
      simp [takeDigits, hd]
  | cons b l ih => simp only [List.cons_append, takeDigits]; split <;> simp [ih]

theorem not_numChar {b : UInt8} (h : isNumberChar b = false) :
    isDigit b = false ∧ b ≠ 0x2d ∧ b ≠ 0x2b ∧ b ≠ 0x2e ∧ b ≠ 0x65 ∧ b ≠ 0x45 := by
  simp [isNumberChar] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem noNumHead_dot {t : List UInt8} (ht : NoNumHead t) : ∀ b t', t = b :: t' → (b == 0x2e) = false := by
  intro b t' h; have := not_numChar (ht b t' h); simp [this.2.2.2.1]

theorem parseFraction_append (l t : List UInt8) (ht : NoNumHead t) :
    parseFraction (l ++ t) = (parseFraction l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' => simp [parseFraction, noNumHead_dot ht b t' rfl]
  | cons b l =>
    simp only [List.cons_append, parseFraction]
    split
    · rw [takeDigits_append l t ht]; split <;> simp_all
    · simp

theorem parseExponent_append (l t : List UInt8) (ht : NoNumHead t) :
    parseExponent (l ++ t) = (parseExponent l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      simp [parseExponent, this.2.2.2.2.1, this.2.2.2.2.2]
  | cons b l =>
    simp only [List.cons_append, parseExponent]
    by_cases he : (b == 101 || b == 69) = true
    · simp only [he, ite_true]
      cases l with
      | nil =>
        cases t with
        | nil => simp [takeDigits]
        | cons c t' =>
          have := not_numChar (ht c t' rfl)
          have h1 : (c == 45) = false := by simp [this.2.1]
          have h2 : (c == 43) = false := by simp [this.2.2.1]
          simp [h1, h2, takeDigits, this.1]
      | cons c l =>
        simp only [List.cons_append]
        by_cases h1 : (c == 45) = true
        · simp only [h1, ite_true, takeDigits_append l t ht]; split <;> simp
        · by_cases h2 : (c == 43) = true
          · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, takeDigits_append l t ht]
            split <;> simp
          · simp only [h1, h2, Bool.false_eq_true, ite_false]
            rw [← List.cons_append, takeDigits_append (c :: l) t ht]; split <;> simp
    · simp [he]

theorem startsExponent_append (s t : List UInt8) (ht : NoNumHead t) :
    startsExponent (s ++ t) = startsExponent s := by
  cases s with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      simp [startsExponent, this.2.2.2.2.1, this.2.2.2.2.2]
  | cons b s => rfl

/-- The part of `parseNumber` after the sign. -/
theorem parseNumber_core_append (u t : List UInt8) (ht : NoNumHead t) (neg : Bool) :
    (match (takeDigits (u ++ t)).fst with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits (u ++ t)).snd with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits (u ++ t)).fst ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) =
    Option.map (fun p => (p.fst, p.snd ++ t))
      (match (takeDigits u).fst with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits u).snd with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits u).fst ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) := by
  rw [takeDigits_append u t ht]
  simp only
  generalize takeDigits u = p
  obtain ⟨d, r⟩ := p
  cases d with
  | nil => rfl
  | cons first more =>
    simp only
    split
    · rfl
    · rw [parseFraction_append r t ht]
      cases parseFraction r with
      | none => rfl
      | some q =>
        obtain ⟨fd, s⟩ := q
        simp only [Option.map_some]
        rw [parseExponent_append s t ht, startsExponent_append s t ht]
        cases parseExponent s with
        | none => rfl
        | some e => obtain ⟨ex, rest⟩ := e; rfl

theorem parseNumber_append (l t : List UInt8) (ht : NoNumHead t) :
    parseNumber (l ++ t) = (parseNumber l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      have h1 : (b == 45) = false := by simp [this.2.1]
      simp [parseNumber, h1, takeDigits, this.1]
  | cons b l =>
    simp only [List.cons_append, parseNumber]
    by_cases h1 : (b == 45) = true
    · simp only [h1, ite_true]
      exact parseNumber_core_append l t ht true
    · simp only [h1, Bool.false_eq_true, ite_false]
      rw [← List.cons_append]
      exact parseNumber_core_append (b :: l) t ht false

/-! ## What `parseNumber` consumes -/

theorem takeDigits_suffix (s : List UInt8) : (takeDigits s).2 <:+ s :=
  ⟨(takeDigits s).1, takeDigits_eq s⟩

theorem digits_suffix {u rest r : List UInt8} {e v : Int} (hu : u <:+ rest)
    (h : (if (takeDigits u).1.isEmpty = true then none else some (v, (takeDigits u).2)) =
      some (e, r)) : r <:+ rest := by
  by_cases he : (takeDigits u).1.isEmpty = true
  · rw [if_pos he] at h; cases h
  · rw [if_neg he] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact (takeDigits_suffix u).trans hu

theorem parseFraction_suffix {s d r : List UInt8} (h : parseFraction s = some (d, r)) : r <:+ s := by
  cases s with
  | nil => simp [parseFraction] at h; obtain ⟨_, rfl⟩ := h; exact List.suffix_refl _
  | cons b rest =>
    simp only [parseFraction] at h
    by_cases hb : (b == 0x2e) = true
    · rw [if_pos hb] at h
      have hs := takeDigits_suffix rest
      revert h hs
      generalize takeDigits rest = td
      obtain ⟨dg, rm⟩ := td
      intro h hs
      by_cases he : dg.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h; exact hs.trans (List.suffix_cons b rest)
    · rw [if_neg hb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact List.suffix_refl _

theorem parseExponent_suffix {s r : List UInt8} {e : Int} (h : parseExponent s = some (e, r)) :
    r <:+ s := by
  cases s with
  | nil => simp [parseExponent] at h; obtain ⟨_, rfl⟩ := h; exact List.suffix_refl _
  | cons b rest =>
    simp only [parseExponent] at h
    by_cases hb : (b == 0x65 || b == 0x45) = true
    · rw [if_pos hb] at h
      refine List.IsSuffix.trans ?_ (List.suffix_cons b rest)
      cases rest with
      | nil => simp [takeDigits] at h
      | cons c rest' =>
        by_cases h1 : (c == 0x2d) = true
        · simp only [h1, ite_true] at h
          exact digits_suffix (List.suffix_cons c rest') h
        · by_cases h2 : (c == 0x2b) = true
          · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at h
            exact digits_suffix (List.suffix_cons c rest') h
          · simp only [h1, h2, Bool.false_eq_true, ite_false] at h
            exact digits_suffix (List.suffix_refl _) h
    · rw [if_neg hb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact List.suffix_refl _

theorem parseNumber_core_suffix {u s r : List UInt8} {n : JsonNumber} (neg : Bool) (hu : u <:+ s)
    (h : (match (takeDigits u).fst with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits u).snd with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits u).fst ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) =
      some (n, r)) : r <:+ s := by
  have hs := (takeDigits_suffix u).trans hu
  revert h hs
  generalize takeDigits u = td
  obtain ⟨dg, rm⟩ := td
  intro h hs
  cases dg with
  | nil => cases h
  | cons first more =>
    simp only at h
    by_cases hz : (first == 48 && !more.isEmpty) = true
    · rw [if_pos hz] at h; cases h
    · rw [if_neg hz] at h
      cases hf : parseFraction rm with
      | none => rw [hf] at h; cases h
      | some fr =>
        obtain ⟨fd, s'⟩ := fr
        rw [hf] at h
        simp only at h
        cases he : parseExponent s' with
        | none => rw [he] at h; cases h
        | some er =>
          obtain ⟨ex, rest⟩ := er
          rw [he] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact (parseExponent_suffix he).trans ((parseFraction_suffix hf).trans hs)

theorem parseNumber_suffix {s r : List UInt8} {n : JsonNumber} (h : parseNumber s = some (n, r)) :
    r <:+ s := by
  cases s with
  | nil => simp [parseNumber, takeDigits] at h
  | cons b t =>
    simp only [parseNumber] at h
    by_cases hb : (b == 0x2d) = true
    · simp only [hb, ite_true] at h
      exact parseNumber_core_suffix true (List.suffix_cons b t) h
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      exact parseNumber_core_suffix false (List.suffix_refl _) h

/-! ## `numberAt` -/

theorem noNumHead_dropWhile (l : List UInt8) : NoNumHead (l.dropWhile isNumberChar) := by
  induction l with
  | nil => intro b t h; cases h
  | cons c l ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih
    · rename_i hc; intro b t h; cases h; simpa using hc

theorem mem_takeWhile_imp {p : UInt8 → Bool} {l : List UInt8} {c : UInt8}
    (h : c ∈ l.takeWhile p) : p c = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i ha; simp at h; rcases h with rfl | h; exact ha; exact ih h
    · simp at h

/-- `numberAt` is the specification's `parseNumber` on the whole suffix, followed by the
    number conversion. -/
theorem numberAt_eq (inp : Input) {p : Nat} (hp : p ≤ inp.bytes.size) :
    numberAt inp p = match parseNumber (inp.bytes.toList.drop p) with
      | none => none
      | some (n, rest) => (toDomNumber n).map (fun d => (d, inp.bytes.size - rest.length)) := by
  unfold numberAt
  simp only
  rw [numberRun_eq inp _ p (Nat.le_refl _)]
  have hsplit := List.takeWhile_append_dropWhile (p := isNumberChar) (l := inp.bytes.toList.drop p)
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_drop, Array.length_toList] at hlen
  conv => rhs; rw [← hsplit, parseNumber_append _ _ (noNumHead_dropWhile _)]
  cases hn : parseNumber ((inp.bytes.toList.drop p).takeWhile isNumberChar) with
  | none => rfl
  | some nr =>
    obtain ⟨n, rr⟩ := nr
    have := JsonSpecFuel.parseNumber_length hn
    simp only [Option.map_some, List.length_append]
    congr 1; funext d; congr 1; omega

/-- What a successful `numberAt` consumed: a non-empty run of number characters. -/
theorem numberAt_some (inp : Input) {p q : Nat} {d : DomNumber} (hp : p ≤ inp.bytes.size)
    (h : numberAt inp p = some (d, q)) :
    ∃ n x rest, parseNumber (inp.bytes.toList.drop p) = some (n, rest) ∧ toDomNumber n = some d ∧
      inp.bytes.toList.drop p = x ++ rest ∧ q = p + x.length ∧ (∀ c ∈ x, isNumberChar c = true) ∧
      x ≠ [] := by
  rw [numberAt_eq inp hp] at h
  split at h
  · cases h
  · rename_i n rest hn
    obtain ⟨d', hd, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    have hsplit := List.takeWhile_append_dropWhile (p := isNumberChar) (l := inp.bytes.toList.drop p)
    rw [← hsplit, parseNumber_append _ _ (noNumHead_dropWhile _)] at hn
    obtain ⟨⟨n', rr⟩, hn', he'⟩ := Option.map_eq_some_iff.1 hn
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    obtain ⟨x, hx⟩ := parseNumber_suffix hn'
    have hlt := JsonSpecFuel.parseNumber_length hn'
    refine ⟨n', x, rr ++ (inp.bytes.toList.drop p).dropWhile isNumberChar, ?_, hd, ?_, ?_, ?_, ?_⟩
    · conv => lhs; rw [← hsplit]
      rw [parseNumber_append _ _ (noNumHead_dropWhile _), hn']; rfl
    · rw [← List.append_assoc, hx, hsplit]
    · have hlen := congrArg List.length hsplit
      have hxl := congrArg List.length hx
      simp only [List.length_append, List.length_drop, Array.length_toList] at hlen hxl ⊢
      omega
    · intro c hc
      have : c ∈ (inp.bytes.toList.drop p).takeWhile isNumberChar := by rw [← hx]; simp [hc]
      exact mem_takeWhile_imp this
    · rintro rfl; rw [List.nil_append] at hx; rw [hx] at hlt; omega

/-! ## Number words are decodable -/

/-- The ranges `decodeNumber` accepts. -/
def NumOK : DomNumber → Prop
  | .int v => -2 ^ 63 ≤ v ∧ v < 2 ^ 63
  | .uint v => 2 ^ 63 ≤ v ∧ v < 2 ^ 64
  | .double b => b.toNat / 2 ^ 52 % 2 ^ 11 ≠ 0x7ff

theorem binary64Bits_lt {a b r : Nat} (h : binary64Bits a b = some r) : r < 0x7ff * 2 ^ 52 := by
  unfold binary64Bits at h
  simp only at h
  by_cases hc : (max (floorLog2 a b - 52) (-1074) + 1074).toNat * 2 ^ 52 +
      roundHalfEven (a * 2 ^ (-max (floorLog2 a b - 52) (-1074)).toNat)
        (b * 2 ^ (max (floorLog2 a b - 52) (-1074)).toNat) < 0x7ff * 2 ^ 52
  · rw [if_pos hc] at h; cases h; exact hc
  · rw [if_neg hc] at h; cases h

theorem toDomNumber_ok {n : JsonNumber} {d : DomNumber} (h : toDomNumber n = some d) : NumOK d := by
  unfold toDomNumber at h
  split at h
  · split at h
    · split at h
      · cases h; simp only [NumOK]; constructor <;> omega
      · cases h
    · split at h
      · cases h; simp only [NumOK]; constructor <;> omega
      · split at h
        · cases h; simp only [NumOK]; constructor <;> omega
        · cases h
  · obtain ⟨bits, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [NumOK]
    unfold decimalToBinary64 at hb
    simp only at hb
    by_cases hm : (n.mantissa == 0) = true
    · rw [if_pos hm] at hb
      cases hb
      cases n.negative <;> decide
    · rw [if_neg hm] at hb
      obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
      have hlt := binary64Bits_lt hb'
      cases n.negative <;> simp <;> omega

end SimdJson.Proofs.ModelCorrect
