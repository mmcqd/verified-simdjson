import SimdJson.Exe.Headline
import SimdJson.Proofs.JsonSpecFuel
import SimdJson.Proofs.Rfc.Complete.Lexical

/-!
# The parser accepts every text the grammar derives (`grammar_complete`)

For each grammar relation, a lemma "the piece, followed by any continuation that the grammar
can put after it, is consumed by the parser with the denoted value". The invariant for values:
entered at `skipWs (text ++ rest)`, `parseValue` returns `(v, r)` with `skipWs r = skipWs rest`
(a value text may begin and end with whitespace, inside its brackets' `Structural` pieces), for
every `rest` whose first non-whitespace byte is `,` `]` `}` or which is all whitespace
(`Follow`). The recursion budget is first shown to exist, then transported to `parseFuel` with
`JsonSpecFuel.parseValue_parseFuel_of_le`.
-/

namespace SimdJson.Proofs.Rfc.Complete

open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Exe SimdJson.Proofs.JsonSpecFuel

/-! ## Continuations -/

/-- What the grammar can put after a value: whitespace, then `,` `]` `}` or nothing. -/
def Follow (rest : List UInt8) : Prop :=
  ∀ c t, skipWs rest = c :: t → c = 0x2C ∨ c = 0x5D ∨ c = 0x7D

theorem follow_of_cons {rest : List UInt8} {c : UInt8} {t : List UInt8} (h : skipWs rest = c :: t)
    (hc : c = 0x2C ∨ c = 0x5D ∨ c = 0x7D) : Follow rest := by
  intro c' t' h'
  rw [h] at h'
  cases h'
  exact hc

theorem isWhitespace_cases {b : UInt8} (h : isWhitespace b = true) :
    b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D := by
  simpa [isWhitespace, or_assoc] using h

theorem follow_numFollow {rest : List UInt8} (h : Follow rest) : NumFollow rest := by
  intro b t hr
  subst hr
  cases hw : isWhitespace b with
  | true => rcases isWhitespace_cases hw with rfl | rfl | rfl | rfl <;> decide
  | false =>
    rcases h b t (skipWs_cons_of_not t hw) with rfl | rfl | rfl <;> decide

/-- The first byte of a number is not one that `parseValue` dispatches on, nor whitespace. -/
theorem number_head {b : UInt8} (h : b = 0x2D ∨ isDigit b = true) :
    b ≠ 0x7B ∧ b ≠ 0x5B ∧ b ≠ 0x22 ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6E ∧
      isWhitespace b = false := by
  rcases h with rfl | h
  · decide
  · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
    have hw : isWhitespace b = false := by
      cases hw : isWhitespace b with
      | false => rfl
      | true => rcases isWhitespace_cases hw with rfl | rfl | rfl | rfl <;> simp at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hw⟩ <;> intro he <;> subst he <;> simp at h

/-! ## Facts about the parser -/

theorem parseElements_nil (f : Nat) : parseElements f [] = none := by
  cases f with
  | zero => simp [parseElements]
  | succ f =>
    cases f with
    | zero => simp [parseElements, parseValue]
    | succ f => simp [parseElements, parseValue]

theorem parseElements_rbracket (f : Nat) (t : List UInt8) : parseElements f (0x5D :: t) = none := by
  cases f with
  | zero => simp [parseElements]
  | succ f =>
    cases f with
    | zero => simp [parseElements, parseValue]
    | succ f => simp [parseElements, parseValue, parseNumber, takeDigits, isDigit]

theorem parseMembers_nil (f : Nat) : parseMembers f [] = none := by
  cases f <;> simp [parseMembers]

theorem parseMembers_rbrace (f : Nat) (t : List UInt8) : parseMembers f (0x7D :: t) = none := by
  cases f <;> simp [parseMembers]

/-! ## The invariants -/

/-- A value text followed by a `Follow` continuation is parsed, up to trailing whitespace. -/
def VOK (text : List UInt8) (v : Json) : Prop :=
  ∀ rest, Follow rest → ∃ f r, parseValue f (skipWs (text ++ rest)) = some (v, r) ∧
    skipWs r = skipWs rest

/-- The inside of an array, followed by `ws ] rest`, is parsed by `parseElements` (or is empty). -/
def EOK (inside : List UInt8) (vs : List Json) : Prop :=
  ∀ rest R, skipWs rest = 0x5D :: R →
    (vs = [] ∧ inside = []) ∨ ∃ f, parseElements f (skipWs (inside ++ rest)) = some (vs, R)

/-- What follows an array element: the closing bracket, or a comma and the remaining elements. -/
def MEOK (more : List UInt8) (vs : List Json) : Prop :=
  ∀ rest R, skipWs rest = 0x5D :: R →
    (vs = [] ∧ skipWs (more ++ rest) = 0x5D :: R) ∨
      ∃ t, skipWs (more ++ rest) = 0x2C :: t ∧ ∃ f, parseElements f (skipWs t) = some (vs, R)

def MOK (inside : List UInt8) (ms : List (List UInt8 × Json)) : Prop :=
  ∀ rest R, skipWs rest = 0x7D :: R →
    (ms = [] ∧ inside = []) ∨ ∃ f, parseMembers f (skipWs (inside ++ rest)) = some (ms, R)

def MMOK (more : List UInt8) (ms : List (List UInt8 × Json)) : Prop :=
  ∀ rest R, skipWs rest = 0x7D :: R →
    (ms = [] ∧ skipWs (more ++ rest) = 0x7D :: R) ∨
      ∃ t, skipWs (more ++ rest) = 0x2C :: t ∧ ∃ f, parseMembers f (skipWs t) = some (ms, R)

/-! ## Scalars -/

theorem scalar_ok {text : List UInt8} {v : Json} {b : UInt8} {t : List UInt8}
    (ht : text = b :: t) (hb : isWhitespace b = false)
    (h : ∀ rest, Follow rest → parseValue 1 (text ++ rest) = some (v, rest)) : VOK text v := by
  intro rest hf
  refine ⟨1, rest, ?_, rfl⟩
  have : skipWs (text ++ rest) = text ++ rest := by
    rw [ht, List.cons_append, skipWs_cons_of_not _ hb]
  rw [this]
  exact h rest hf

theorem false_ok : VOK [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false) :=
  scalar_ok rfl rfl (fun rest _ => by simp [parseValue, dropPrefix])

theorem null_ok : VOK [0x6E, 0x75, 0x6C, 0x6C] .null :=
  scalar_ok rfl rfl (fun rest _ => by simp [parseValue, dropPrefix])

theorem true_ok : VOK [0x74, 0x72, 0x75, 0x65] (.bool true) :=
  scalar_ok rfl rfl (fun rest _ => by simp [parseValue, dropPrefix])

theorem number_value_ok {s : List UInt8} {n : JsonNumber} (h : Number s n) :
    VOK s (.number n) := by
  obtain ⟨b, t, ht, hb⟩ := (number_ok h (rest := []) (fun _ _ h => by cases h)).2.2
  obtain ⟨h1, h2, h3, h4, h5, h6, hw⟩ := number_head hb
  refine scalar_ok ht hw (fun rest hf => ?_)
  have hn := (number_ok h (follow_numFollow hf)).1
  rw [ht, List.cons_append] at hn ⊢
  simp [parseValue, h1, h2, h3, h4, h5, h6, hn]

theorem string_value_ok {s content : List UInt8} (h : Str s content) :
    VOK s (.string content) := by
  obtain ⟨body, hs, _⟩ := str_ok h []
  refine scalar_ok (b := 0x22) (t := body ++ [0x22]) (by simpa using hs) rfl (fun rest _ => ?_)
  obtain ⟨body', hs', hp⟩ := str_ok h rest
  rw [hs']
  simp [parseValue, hp]

/-! ## Arrays -/

theorem array_ok {open_ inside close : List UInt8} {vs : List Json}
    (ho : Structural 0x5B open_) (he : EOK inside vs) (hc : Structural 0x5D close) :
    VOK (open_ ++ inside ++ close) (.array vs) := by
  intro rest _
  obtain ⟨a, ha, h1⟩ := skipWs_structural (by decide) ho (inside ++ (close ++ rest))
  obtain ⟨a2, ha2, h2⟩ := skipWs_structural (by decide) hc rest
  have hX := skipWs_ws_append ha (inside ++ (close ++ rest))
  have hr : skipWs (a2 ++ rest) = skipWs rest := skipWs_ws_append ha2 rest
  simp only [List.append_assoc] at h1 ⊢
  rw [h1]
  rcases he (close ++ rest) (a2 ++ rest) h2 with ⟨rfl, rfl⟩ | ⟨f, hf⟩
  · refine ⟨1, a2 ++ rest, ?_, hr⟩
    rw [List.nil_append, h2] at hX
    simp [parseValue, hX]
  · cases hs : skipWs (inside ++ (close ++ rest)) with
    | nil => rw [hs, parseElements_nil] at hf; cases hf
    | cons c t =>
      rw [hs] at hf
      have hc' : c ≠ 0x5D := by
        rintro rfl; rw [parseElements_rbracket] at hf; cases hf
      rw [hs] at hX
      refine ⟨f + 1, a2 ++ rest, ?_, hr⟩
      simp [parseValue, hX, hc', hf]

theorem elements_some {first more : List UInt8} {v : Json} {vs : List Json}
    (hv : VOK first v) (hm : MEOK more vs) {rest R : List UInt8}
    (hr : skipWs rest = 0x5D :: R) :
    ∃ f, parseElements f (skipWs (first ++ (more ++ rest))) = some (v :: vs, R) := by
  rcases hm rest R hr with ⟨rfl, h1⟩ | ⟨t, h1, f2, h2⟩
  · obtain ⟨f, r, hp, hr'⟩ := hv (more ++ rest) (follow_of_cons h1 (by simp))
    refine ⟨f + 1, ?_⟩
    simp [parseElements, hp, hr', h1]
  · obtain ⟨f, r, hp, hr'⟩ := hv (more ++ rest) (follow_of_cons h1 (by simp))
    have hp' := parseValue_mono hp (Nat.le_max_left f f2)
    have h2' := parseElements_mono h2 (Nat.le_max_right f f2)
    refine ⟨max f f2 + 1, ?_⟩
    simp [parseElements, hp', hr', h1, h2']

theorem moreElements_cons {comma next more : List UInt8} {v : Json} {vs : List Json}
    (hc : Structural 0x2C comma) (hv : VOK next v) (hm : MEOK more vs) :
    MEOK (comma ++ next ++ more) (v :: vs) := by
  intro rest R hr
  right
  obtain ⟨a, ha, h1⟩ := skipWs_structural (by decide) hc (next ++ (more ++ rest))
  refine ⟨a ++ (next ++ (more ++ rest)), by simpa only [List.append_assoc] using h1, ?_⟩
  rw [skipWs_ws_append ha]
  exact elements_some hv hm hr

/-! ## Objects -/

theorem object_ok {open_ inside close : List UInt8} {ms : List (List UInt8 × Json)}
    (ho : Structural 0x7B open_) (he : MOK inside ms) (hc : Structural 0x7D close) :
    VOK (open_ ++ inside ++ close) (.object ms) := by
  intro rest _
  obtain ⟨a, ha, h1⟩ := skipWs_structural (by decide) ho (inside ++ (close ++ rest))
  obtain ⟨a2, ha2, h2⟩ := skipWs_structural (by decide) hc rest
  have hX := skipWs_ws_append ha (inside ++ (close ++ rest))
  have hr : skipWs (a2 ++ rest) = skipWs rest := skipWs_ws_append ha2 rest
  simp only [List.append_assoc] at h1 ⊢
  rw [h1]
  rcases he (close ++ rest) (a2 ++ rest) h2 with ⟨rfl, rfl⟩ | ⟨f, hf⟩
  · refine ⟨1, a2 ++ rest, ?_, hr⟩
    rw [List.nil_append, h2] at hX
    simp [parseValue, hX]
  · cases hs : skipWs (inside ++ (close ++ rest)) with
    | nil => rw [hs, parseMembers_nil] at hf; cases hf
    | cons c t =>
      rw [hs] at hf
      have hc' : c ≠ 0x7D := by
        rintro rfl; rw [parseMembers_rbrace] at hf; cases hf
      rw [hs] at hX
      refine ⟨f + 1, a2 ++ rest, ?_, hr⟩
      simp [parseValue, hX, hc', hf]

theorem members_some {name colon value more : List UInt8} {key : List UInt8} {v : Json}
    {ms : List (List UInt8 × Json)}
    (hs : Str name key) (hc : Structural 0x3A colon) (hv : VOK value v) (hm : MMOK more ms)
    {rest R : List UInt8} (hr : skipWs rest = 0x7D :: R) :
    ∃ f, parseMembers f (skipWs (name ++ (colon ++ (value ++ (more ++ rest))))) =
      some ((key, v) :: ms, R) := by
  obtain ⟨body, hn, hb⟩ := str_ok hs (colon ++ (value ++ (more ++ rest)))
  obtain ⟨a, ha, h1⟩ := skipWs_structural (by decide) hc (value ++ (more ++ rest))
  have hY := skipWs_ws_append ha (value ++ (more ++ rest))
  have hq : skipWs (name ++ (colon ++ (value ++ (more ++ rest)))) =
      0x22 :: (body ++ 0x22 :: (colon ++ (value ++ (more ++ rest)))) := by
    rw [hn]; exact skipWs_cons_of_not _ rfl
  rw [hq]
  rcases hm rest R hr with ⟨rfl, h2⟩ | ⟨t, h2, f2, h3⟩
  · obtain ⟨f, r, hp, hr'⟩ := hv (more ++ rest) (follow_of_cons h2 (by simp))
    refine ⟨f + 1, ?_⟩
    simp [parseMembers, hb, h1, hY, hp, hr', h2]
  · obtain ⟨f, r, hp, hr'⟩ := hv (more ++ rest) (follow_of_cons h2 (by simp))
    have hp' := parseValue_mono hp (Nat.le_max_left f f2)
    have h3' := parseMembers_mono h3 (Nat.le_max_right f f2)
    refine ⟨max f f2 + 1, ?_⟩
    simp [parseMembers, hb, h1, hY, hp', hr', h2, h3']

theorem moreMembers_cons {comma name colon value more : List UInt8} {key : List UInt8}
    {v : Json} {ms : List (List UInt8 × Json)}
    (hc : Structural 0x2C comma) (hs : Str name key) (hcol : Structural 0x3A colon)
    (hv : VOK value v) (hm : MMOK more ms) :
    MMOK (comma ++ name ++ colon ++ value ++ more) ((key, v) :: ms) := by
  intro rest R hr
  right
  obtain ⟨a, ha, h1⟩ :=
    skipWs_structural (by decide) hc (name ++ (colon ++ (value ++ (more ++ rest))))
  refine ⟨a ++ (name ++ (colon ++ (value ++ (more ++ rest)))),
    by simpa only [List.append_assoc] using h1, ?_⟩
  rw [skipWs_ws_append ha]
  exact members_some hs hcol hv hm hr

/-! ## The mutual induction over derivations -/

mutual
theorem value_ok : ∀ {text : List UInt8} {v : Json}, Value text v → VOK text v
  | _, _, .false => false_ok
  | _, _, .null => null_ok
  | _, _, .true => true_ok
  | _, _, .object ho hm hc => object_ok ho (members_ok hm) hc
  | _, _, .array ho he hc => array_ok ho (elements_ok he) hc
  | _, _, .number hn => number_value_ok hn
  | _, _, .string hs => string_value_ok hs

theorem elements_ok : ∀ {inside : List UInt8} {vs : List Json}, Elements inside vs → EOK inside vs
  | _, _, .none => fun _ _ _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .some hv hm => fun _ _ hr => Or.inr (by
      simpa only [List.append_assoc] using elements_some (value_ok hv) (moreElements_ok hm) hr)

theorem moreElements_ok : ∀ {more : List UInt8} {vs : List Json},
    MoreElements more vs → MEOK more vs
  | _, _, .nil => fun _ _ hr => Or.inl ⟨rfl, by simpa using hr⟩
  | _, _, .cons hc hv hm => moreElements_cons hc (value_ok hv) (moreElements_ok hm)

theorem members_ok : ∀ {inside : List UInt8} {ms : List (List UInt8 × Json)},
    Members inside ms → MOK inside ms
  | _, _, .none => fun _ _ _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .some hs hc hv hm => fun _ _ hr => Or.inr (by
      simpa only [List.append_assoc] using
        members_some hs hc (value_ok hv) (moreMembers_ok hm) hr)

theorem moreMembers_ok : ∀ {more : List UInt8} {ms : List (List UInt8 × Json)},
    MoreMembers more ms → MMOK more ms
  | _, _, .nil => fun _ _ hr => Or.inl ⟨rfl, by simpa using hr⟩
  | _, _, .cons hc hs hcol hv hm =>
      moreMembers_cons hc hs hcol (value_ok hv) (moreMembers_ok hm)
end

end SimdJson.Proofs.Rfc.Complete

namespace SimdJson.Exe

open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Proofs.Rfc.Complete
  SimdJson.Proofs.JsonSpecFuel

/-- **The parser accepts every text the grammar derives, with the same value**, and its
    recursion budget `parseFuel` is enough. -/
theorem grammar_complete : GrammarCompleteStatement := by
  intro s value ⟨before, text, after, hb, hv, ha, hs⟩
  subst hs
  have hnil : skipWs after = [] := by
    simpa [skipWs] using skipWs_ws_append ha []
  have hf : Follow after := by
    intro c t h; rw [hnil] at h; cases h
  obtain ⟨f, r, hp, hr⟩ := value_ok hv after hf
  have hsk : skipWs (before ++ text ++ after) = skipWs (text ++ after) := by
    rw [List.append_assoc, skipWs_ws_append hb]
  have hlen : (skipWs (text ++ after)).length ≤ (before ++ text ++ after).length := by
    have := skipWs_length_le (text ++ after)
    simp only [List.length_append] at this ⊢
    omega
  unfold parseText
  rw [hsk, parseValue_parseFuel_of_le hp hlen]
  simp [hr, hnil]

end SimdJson.Exe
