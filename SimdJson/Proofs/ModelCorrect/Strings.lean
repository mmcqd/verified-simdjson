import SimdJson.Proofs.ModelCorrect.Index

/-!
# Strings: the model's `unescape` against the specification's `parseStringBody`
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2

theorem prependDecoded_eq_some {d out rest : List UInt8} {r : Option (List UInt8 × List UInt8)} :
    prependDecoded d r = some (out, rest) ↔ ∃ out', r = some (out', rest) ∧ out = d ++ out' := by
  cases r with
  | none => simp [prependDecoded]
  | some p =>
    obtain ⟨a, b⟩ := p
    simp only [prependDecoded, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨a, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

theorem hexDigit_ne {h : UInt8} {v : Nat} (hh : hexDigit h = some v) : h ≠ 0x22 ∧ h ≠ 0x5c := by
  constructor <;> (intro e; subst e; simp [hexDigit] at hh)

theorem hex4_ne {a b c d : UInt8} {v : Nat} (h : hex4 a b c d = some v) :
    (a ≠ 0x22 ∧ a ≠ 0x5c) ∧ (b ≠ 0x22 ∧ b ≠ 0x5c) ∧ (c ≠ 0x22 ∧ c ≠ 0x5c) ∧ (d ≠ 0x22 ∧ d ≠ 0x5c) := by
  simp only [hex4] at h
  cases ha : hexDigit a <;> cases hb : hexDigit b <;> cases hc : hexDigit c <;>
    cases hd : hexDigit d <;> simp_all [Option.bind] <;>
    exact ⟨hexDigit_ne ha, hexDigit_ne hb, hexDigit_ne hc, hexDigit_ne hd⟩

theorem strTok_hex4 {a b c d : UInt8} {v : Nat} (h : hex4 a b c d = some v) (t : List UInt8) :
    strTok (a :: b :: c :: d :: t) = strTok t := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hex4_ne h
  rw [strTok_cons_plain a1 a2, strTok_cons_plain b1 b2, strTok_cons_plain c1 c2,
    strTok_cons_plain d1 d2]

/-- Accept direction: a string body the specification parses is, up to its closing quote, a
    Stage 1 string content that `unescape` decodes to the same bytes without control
    characters. -/
theorem psb_acc (l out rest : List UInt8) (h : parseStringBody l = some (out, rest)) :
    ∃ c, l = c ++ 0x22 :: rest ∧ strTok c = true ∧ unescape c = some (out, false) := by
  fun_induction parseStringBody l generalizing out rest with
  | case2 b t hq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have : b = 0x22 := by simpa using hq
    subst this; exact ⟨[], rfl, rfl, rfl⟩
  | case4 b t hq hc hb ih =>
    obtain ⟨out', h1, rfl⟩ := prependDecoded_eq_some.1 h
    obtain ⟨c, rfl, hc', hu⟩ := ih _ _ h1
    have h22 : b ≠ 0x22 := by simpa using hq
    have h5c : b ≠ 0x5c := by simpa using hb
    refine ⟨b :: c, rfl, by rw [strTok_cons_plain h22 h5c]; exact hc', ?_⟩
    rw [unescape.eq_def]; simp [h5c, hu, hc]
  | case7 b1 hq hc hb b t hu' ch hse ih =>
    have : b1 = 0x5c := by simpa using hb
    subst this
    obtain ⟨out', h1, rfl⟩ := prependDecoded_eq_some.1 h
    obtain ⟨c, rfl, hc', hu⟩ := ih _ _ h1
    refine ⟨0x5c :: b :: c, rfl, by rw [strTok_bs]; exact hc', ?_⟩
    rw [unescape.eq_def]; simp [hu, hu', hse]
  | case9 b1 hq hc hb b hu' h1 h2 h3 h4 ah low hx hlow ih =>
    have : b1 = 0x5c := by simpa using hb
    subst this
    have : b = 0x75 := by simpa using hu'
    subst this
    obtain ⟨out', e1, rfl⟩ := prependDecoded_eq_some.1 h
    obtain ⟨c, rfl, hc', hu⟩ := ih _ _ e1
    refine ⟨0x5c :: 0x75 :: h1 :: h2 :: h3 :: h4 :: c, rfl,
      by rw [strTok_bs, strTok_hex4 hx]; exact hc', ?_⟩
    rw [unescape.eq_def]; simp [hx, hlow, hu]
  | case12 b1 hq hc hb b hu' h1 h2 h3 h4 low1 hx1 hl1 hl2 bs u l1 l2 l3 l4 ap hbu low hx2 hlow ih =>
    have : b1 = 0x5c := by simpa using hb
    subst this
    have : b = 0x75 := by simpa using hu'
    subst this
    have hbu' : bs = 0x5c ∧ u = 0x75 := by simpa using hbu
    obtain ⟨rfl, rfl⟩ := hbu'
    obtain ⟨out', e1, hout⟩ := prependDecoded_eq_some.1 h
    obtain ⟨c, rfl, hc', hu⟩ := ih _ _ e1
    rw [hout]
    refine ⟨0x5c :: 0x75 :: h1 :: h2 :: h3 :: h4 :: 0x5c :: 0x75 :: l1 :: l2 :: l3 :: l4 :: c, rfl,
      by rw [strTok_bs, strTok_hex4 hx1, strTok_bs, strTok_hex4 hx2]; exact hc', ?_⟩
    rw [unescape.eq_def]; simp [hx1, hl1, hl2, hx2, hlow, hu]
  | _ => cases h

/-- Sound direction: on a Stage 1 string content, if `unescape` succeeds without control
    characters then the specification parses the string the same way. -/
theorem psb_snd (c out r : List UInt8) (hc : strTok c = true) (h : unescape c = some (out, false)) :
    parseStringBody (c ++ 0x22 :: r) = some (out, r) := by
  fun_induction unescape c generalizing out with
  | case1 =>
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h; subst h
    rw [List.nil_append, parseStringBody.eq_def]; simp
  | case2 b t hb ih =>
    obtain ⟨⟨o', cc⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not] at he
    obtain ⟨rfl, rfl, hlt⟩ := he
    have h5c : b ≠ 0x5c := by simpa using hb
    have h22 : b ≠ 0x22 := by rintro rfl; cases t <;> simp [strTok] at hc
    rw [strTok_cons_plain h22 h5c] at hc
    rw [List.cons_append, parseStringBody.eq_def]
    simp [h22, hlt, h5c, ih _ hc hu, prependDecoded]
  | case5 b1 hb1 x ae hx ch hse ih =>
    have : b1 = 0x5c := by simpa using hb1
    subst this
    obtain ⟨⟨o', cc⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [strTok_bs] at hc
    rw [List.cons_append, List.cons_append, parseStringBody.eq_def]
    simp [hx, hse, ih _ hc hu, prependDecoded]
  | case7 b1 hb1 x hx h1 h2 h3 h4 ah low hhex hlow ih =>
    have : b1 = 0x5c := by simpa using hb1
    subst this
    have : x = 0x75 := by simpa using hx
    subst this
    obtain ⟨⟨o', cc⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [strTok_bs, strTok_hex4 hhex] at hc
    simp only [List.cons_append]
    rw [parseStringBody.eq_def]
    simp [hhex, hlow, ih _ hc hu, prependDecoded]
  | case10 b1 hb1 x hx h1 h2 h3 h4 low1 hhex1 hl1 hl2 b2 u l1 l2 l3 l4 ap hbu low hhex2 hlow ih =>
    have : b1 = 0x5c := by simpa using hb1
    subst this
    have : x = 0x75 := by simpa using hx
    subst this
    have hbu' : b2 = 0x5c ∧ u = 0x75 := by simpa using hbu
    obtain ⟨rfl, rfl⟩ := hbu'
    obtain ⟨⟨o', cc⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨hout, rfl⟩ := he
    rw [← hout]
    rw [strTok_bs, strTok_hex4 hhex1, strTok_bs, strTok_hex4 hhex2] at hc
    simp only [List.cons_append]
    rw [parseStringBody.eq_def]
    simp [hhex1, hl1, hl2, hhex2, hlow, ih _ hc hu, prependDecoded]
  | _ => cases h

/-- A string content without backslashes is copied by `unescape`. -/
theorem unescape_raw (c : List UInt8) (h : ∀ x ∈ c, x ≠ 0x5c) :
    unescape c = some (c, c.any (fun x => decide (x < 0x20))) := by
  induction c with
  | nil => rw [unescape.eq_def]; rfl
  | cons b t ih =>
    have hb : b ≠ 0x5c := h b (by simp)
    rw [unescape.eq_def]
    simp [hb, ih (fun x hx => h x (by simp [hx])), Bool.or_comm]

end SimdJson.Proofs.ModelCorrect
