import SimdJson.Proofs.Fallback.Scan

/-!
# The fallback's scan reads what `parseNumber` reads

On the text of a number that `parseNumber` accepts, `fbParse` returns a digit state satisfying
`Inv` for the number's mantissa (`fbParse_spec`), with the exponent either absent or read by
`expDigits` from the same digits as `parseExponent`.
-/

namespace SimdJson.Proofs.Fallback

open SimdJson.Spec SimdJson.Model.Stage2

/-! ## `parseNumber`, piece by piece -/

/-- `parseNumber` after the sign. -/
def parseRest (negative : Bool) (s : List UInt8) : Option (JsonNumber × List UInt8) :=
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

theorem parseNumber_cons (b : UInt8) (L : List UInt8) :
    parseNumber (b :: L) = if b == 0x2d then parseRest true L else parseRest false (b :: L) := by
  cases hb : (b == 0x2d) <;> simp only [parseNumber, parseRest, hb] <;> rfl

theorem parseRest_some {neg : Bool} {s : List UInt8} {n : JsonNumber} {rest : List UInt8}
    (h : parseRest neg s = some (n, rest)) :
    ∃ ds s1 fr s2 e, takeDigits s = (ds, s1) ∧ ds ≠ [] ∧ parseFraction s1 = some (fr, s2) ∧
      parseExponent s2 = some (e, rest) ∧ n.negative = neg ∧
      n.mantissa = decimalValue (ds ++ fr) ∧ n.exponent = e - fr.length := by
  unfold parseRest at h
  generalize takeDigits s = t at h
  obtain ⟨ds, s1⟩ := t
  simp only at h
  split at h
  · cases h
  · rename_i first more
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i fr s2 hfr
        split at h
        · cases h
        · rename_i e rest' hex
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, _, fr, s2, e, rfl, by simp, hfr, hex, rfl, rfl, rfl⟩

theorem parseFraction_cases {s fr s2 : List UInt8} (h : parseFraction s = some (fr, s2)) :
    (fr = [] ∧ s2 = s ∧ ∀ b t, s = b :: t → b ≠ 0x2e) ∨
      (∃ t, s = 0x2e :: t ∧ takeDigits t = (fr, s2)) := by
  unfold parseFraction at h
  split at h
  · rename_i b rest
    split at h
    · rename_i hb
      simp only [beq_iff_eq] at hb
      subst hb
      right
      refine ⟨rest, rfl, ?_⟩
      generalize takeDigits rest = t at h
      obtain ⟨d, r⟩ := t
      simp only at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      left
      refine ⟨rfl, rfl, fun b' t' he => ?_⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simpa using hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    left
    exact ⟨rfl, rfl, fun b t he => by cases he⟩

theorem parseExponent_nonexp {s e rest} (h : parseExponent s = some (e, rest))
    (hs : ∀ b t, s = b :: t → isExpChar b = false) : e = 0 := by
  unfold parseExponent at h
  split at h
  · rename_i b t
    have hb := hs b t rfl
    unfold isExpChar at hb
    rw [if_neg (by simp [hb])] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

theorem parseExponent_exp {b : UInt8} {t : List UInt8} {e : Int} {rest : List UInt8}
    (hb : isExpChar b = true) (h : parseExponent (b :: t) = some (e, rest)) :
    ∃ (sg : Bool) (t2 ds : List UInt8),
      ((sg = true ∧ t = 0x2d :: t2) ∨ (sg = false ∧ t = 0x2b :: t2) ∨
        (sg = false ∧ t2 = t ∧ ∀ c t', t = c :: t' → c ≠ 0x2d ∧ c ≠ 0x2b)) ∧
      takeDigits t2 = (ds, rest) ∧ ds ≠ [] ∧
      e = if sg then -(decimalValue ds : Int) else decimalValue ds := by
  unfold isExpChar at hb
  cases t with
  | nil => simp [parseExponent, hb, takeDigits] at h
  | cons c t' =>
    by_cases h1 : c = 0x2d
    · subst h1
      simp [parseExponent, hb] at h
      obtain ⟨hne, he, hr⟩ := h
      exact ⟨true, t', _, Or.inl ⟨rfl, rfl⟩, Prod.ext rfl hr, hne, by simp [he]⟩
    · by_cases h2 : c = 0x2b
      · subst h2
        simp [parseExponent, hb] at h
        obtain ⟨hne, he, hr⟩ := h
        exact ⟨false, t', _, Or.inr (Or.inl ⟨rfl, rfl⟩), Prod.ext rfl hr, hne, by simp [he]⟩
      · have e1 : (c == 0x2d) = false := by simpa using h1
        have e2 : (c == 0x2b) = false := by simpa using h2
        simp [parseExponent, hb, e1, e2] at h
        obtain ⟨hne, he, hr⟩ := h
        refine ⟨false, c :: t', _, Or.inr (Or.inr ⟨rfl, rfl, fun c' t'' he' => ?_⟩),
          Prod.ext rfl hr, hne, by simp [he]⟩
        simp only [List.cons.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        exact ⟨h1, h2⟩

/-! ## The exponent part of the fallback's scan -/

/-- `fbParse` from the position after the mantissa's digits. -/
def fbExpTail (inp : Input) (i : Nat) (s : St) : List Nat × Bool × Int :=
  if inp.bytes.size ≤ i then (s.1, s.2.1, s.2.2)
  else if !isExpChar (byte inp i) then (s.1, s.2.1, s.2.2)
  else if inp.bytes.size ≤ i + 1 then (s.1, s.2.1, s.2.2)
  else
    let b1 := byte inp (i + 1)
    let es := if isSignChar b1 then i + 2 else i + 1
    let a := (expDigits inp (inp.bytes.size - es) es 0).2
    (s.1, s.2.1, if b1 == 0x2d then s.2.2 - a else s.2.2 + a)

/-- What the exponent part reads. -/
def ExpOK (s : St) (e : Int) (out : List Nat × Bool × Int) : Prop :=
  (out = (s.1, s.2.1, s.2.2) ∧ e = 0) ∨
    ∃ (sg : Bool) (L : List Nat), (∀ d ∈ L, d < 10) ∧
      out = (s.1, s.2.1, if sg then s.2.2 - L.foldl stepE 0 else s.2.2 + L.foldl stepE 0) ∧
      e = if sg then -(val L : Int) else val L

theorem expTail_spec (inp : Input) (i : Nat) (s : St) (e : Int) (rest : List UInt8)
    (hi : i ≤ inp.bytes.size)
    (h : parseExponent (numberRun inp (inp.bytes.size - i) i) = some (e, rest)) :
    ExpOK s e (fbExpTail inp i s) := by
  unfold fbExpTail
  by_cases h1 : inp.bytes.size ≤ i
  · rw [if_pos h1]
    rw [numberRun_end inp i h1] at h
    exact Or.inl ⟨rfl, parseExponent_nonexp h (fun b t he => by cases he)⟩
  rw [if_neg h1]
  have hlt : i < inp.bytes.size := by omega
  rw [numberRun_at inp i hlt] at h
  cases h2 : isExpChar (byte inp i)
  · rw [if_pos (by simp [h2])]
    refine Or.inl ⟨rfl, parseExponent_nonexp h (fun b t he => ?_)⟩
    split at he
    · simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h2
    · cases he
  rw [if_neg (by simp [h2])]
  have hnc : isNumberChar (byte inp i) = true := by
    unfold isExpChar at h2; unfold isNumberChar; simp only [Bool.or_eq_true] at h2 ⊢
    rcases h2 with h | h <;> simp [h]
  rw [if_pos hnc] at h
  obtain ⟨sg, t2, ds, hsg, htd, hne, he⟩ := parseExponent_exp h2 h
  by_cases h3 : inp.bytes.size ≤ i + 1
  · exfalso
    rw [numberRun_end inp (i + 1) h3] at hsg
    rcases hsg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, rfl, _⟩
    · cases h
    · cases h
    · simp [takeDigits] at htd; exact hne htd.1
  rw [if_neg h3]
  simp only
  have hlt1 : i + 1 < inp.bytes.size := by omega
  rw [numberRun_at inp (i + 1) hlt1] at hsg
  -- the three sign cases
  have key : ∀ (es : Nat), es ≤ inp.bytes.size →
      t2 = numberRun inp (inp.bytes.size - es) es →
      ∃ L : List Nat, (∀ d ∈ L, d < 10) ∧ (expDigits inp (inp.bytes.size - es) es 0).2 =
        L.foldl stepE 0 ∧ decimalValue ds = val L := by
    intro es hes ht2
    obtain ⟨ds', h1', h2', _, h4'⟩ := scan_exp inp (inp.bytes.size - es) es 0 hes (by omega)
    rw [← ht2, htd] at h1'
    simp only [Prod.mk.injEq] at h1'
    obtain ⟨rfl, _⟩ := h1'
    exact ⟨ds.map digitVal, digits_lt h2', by rw [h4'], decimalValue_eq ds⟩
  rcases hsg with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl, hb⟩
  · -- `-`
    split at hb
    · rename_i hn
      simp only [List.cons.injEq] at hb
      obtain ⟨hb1, ht⟩ := hb
      have hes : (if isSignChar (byte inp (i + 1)) = true then i + 2 else i + 1) = i + 2 := by
        simp [isSignChar, hb1]
      simp only [hes]
      obtain ⟨L, hL, ha, hv⟩ := key (i + 2) (by omega) (by rw [← ht])
      refine Or.inr ⟨true, L, hL, ?_, ?_⟩
      · rw [ha]; simp [hb1]
      · rw [he, hv]
    · cases hb
  · -- `+`
    split at hb
    · simp only [List.cons.injEq] at hb
      obtain ⟨hb1, ht⟩ := hb
      have hes : (if isSignChar (byte inp (i + 1)) = true then i + 2 else i + 1) = i + 2 := by
        simp [isSignChar, hb1]
      simp only [hes]
      obtain ⟨L, hL, ha, hv⟩ := key (i + 2) (by omega) (by rw [← ht])
      refine Or.inr ⟨false, L, hL, ?_, ?_⟩
      · rw [ha]; simp [hb1]
      · rw [he, hv]
    · cases hb
  · -- no sign
    have hns : isSignChar (byte inp (i + 1)) = false := by
      cases hs : isSignChar (byte inp (i + 1))
      · rfl
      · have hn : isNumberChar (byte inp (i + 1)) = true := by
          unfold isSignChar at hs; unfold isNumberChar
          simp only [Bool.or_eq_true, beq_iff_eq] at hs ⊢
          rcases hs with h | h <;> simp [h]
        have := hb (byte inp (i + 1)) _ (by rw [if_pos hn])
        simp [isSignChar, this.1, this.2] at hs
    have hnm : (byte inp (i + 1) == 0x2d) = false := by
      unfold isSignChar at hns; simp only [Bool.or_eq_false_iff] at hns; exact hns.2
    simp only [hns, hnm, Bool.false_eq_true, if_false]
    obtain ⟨L, hL, ha, hv⟩ := key (i + 1) (by omega) (by rw [numberRun_at inp (i + 1) hlt1])
    refine Or.inr ⟨false, L, hL, ?_, ?_⟩
    · rw [ha]; simp
    · rw [he, hv]


/-! ## The whole scan -/

theorem mantissa_val (ds fr : List UInt8) :
    decimalValue (ds ++ fr) =
      (fr.map digitVal).foldl (fun acc d => acc * 10 + d) (val (ds.map digitVal)) := by
  rw [decimalValue_eq, List.map_append]
  simp only [val, List.foldl_append]

/-- **The fallback's scan of an accepted number**: the digit state describes the mantissa
    (`Inv`), and the exponent is read alike. -/
theorem fbParse_spec (inp : Input) (p : Nat) (n : JsonNumber) (rest : List UInt8)
    (hp : p < inp.bytes.size)
    (h : parseNumber (numberRun inp (inp.bytes.size - p) p) = some (n, rest)) :
    n.negative = (byte inp p == 0x2d) ∧
    ∃ (f cnt : Nat) (s : St) (e : Int), Inv n.mantissa f cnt s ∧ cnt ≤ inp.bytes.size ∧
      f ≤ cnt ∧ n.exponent = e - f ∧ ExpOK s e (fbParse inp p) := by
  have hS := numberRun_at inp p hp
  have hnc : isNumberChar (byte inp p) = true := by
    cases hc : isNumberChar (byte inp p)
    · rw [hS, hc] at h; simp [parseNumber, takeDigits] at h
    · rfl
  rw [hS, if_pos hnc, parseNumber_cons] at h
  obtain ⟨d0, hd0, hd0le, hrest⟩ : ∃ d0, (if byte inp p == 0x2d then p + 1 else p) = d0 ∧
      d0 ≤ inp.bytes.size ∧
      parseRest (byte inp p == 0x2d) (numberRun inp (inp.bytes.size - d0) d0) =
        some (n, rest) := by
    cases hm : (byte inp p == 0x2d)
    · refine ⟨p, by simp, by omega, ?_⟩
      rw [hS, if_pos hnc]; simpa [hm] using h
    · refine ⟨p + 1, by simp, by omega, ?_⟩
      simpa [hm] using h
  obtain ⟨ds, s1, fr, s2, e, htd, _, hfr, hex, hneg, hman, hexp⟩ := parseRest_some hrest
  refine ⟨hneg, ?_⟩
  obtain ⟨ds', htd', hdig1, hlen1, hint⟩ :=
    scan_int inp (inp.bytes.size - d0) d0 ([], false, 0) hd0le (by omega)
  rw [htd] at htd'
  simp only [Prod.mk.injEq] at htd'
  obtain ⟨rfl, hs1⟩ := htd'
  rw [show inp.bytes.size - d0 - ds.length = inp.bytes.size - (d0 + ds.length) by omega] at hs1
  have hinv1 := inv_foldI (ds.map digitVal) (digits_lt hdig1) 0 0 ([], false, 0) inv_init
  generalize hst1 : (ds.map digitVal).foldl stepI ([], false, 0) = st1 at hint hinv1
  obtain ⟨digs1, trunc1, fe1⟩ := st1
  simp only at hint
  rw [hman, mantissa_val]
  by_cases hA : inp.bytes.size ≤ d0 + ds.length
  · -- the input ends after the integer digits
    rw [numberRun_end inp _ hA] at hs1
    subst hs1
    have hfr' : fr = [] ∧ s2 = [] := by
      simp only [parseFraction, Option.some.injEq, Prod.mk.injEq] at hfr
      exact ⟨hfr.1.symm, hfr.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hfr'
    have he0 : e = 0 := parseExponent_nonexp hex (fun b t h => by cases h)
    subst he0
    refine ⟨0, ds.length, (digs1, trunc1, fe1), 0, by simpa [val] using hinv1, by omega,
      by omega, by simpa using hexp, Or.inl ⟨?_, rfl⟩⟩
    simp only [fbParse, hd0, hint, hA, if_true]
  have hB : d0 + ds.length < inp.bytes.size := by omega
  rw [numberRun_at inp _ hB] at hs1
  rcases parseFraction_cases hfr with ⟨rfl, rfl, hnd⟩ | ⟨t, rfl, htd2⟩
  · -- no fraction
    have hnd' : (byte inp (d0 + ds.length) == 0x2e) = false := by
      cases hb : isNumberChar (byte inp (d0 + ds.length))
      · rw [hb] at hs1
        have : byte inp (d0 + ds.length) ≠ 0x2e := fun he => by
          simp [isNumberChar, he] at hb
        simpa using this
      · rw [hb] at hs1
        simpa using hnd _ _ hs1
    have hfb : fbParse inp p = fbExpTail inp (d0 + ds.length) (digs1, trunc1, fe1) := by
      simp only [fbParse, fbExpTail, hd0, hint, hA, if_false, hnd', Bool.false_eq_true]
    rw [hfb]
    refine ⟨0, ds.length, (digs1, trunc1, fe1), e, by simpa [val] using hinv1, by omega,
      by omega, by simpa using hexp, ?_⟩
    apply expTail_spec inp _ _ e rest (by omega)
    rw [numberRun_at inp _ hB, ← hs1]; exact hex
  · -- a fraction
    have hdot : byte inp (d0 + ds.length) = 0x2e ∧
        t = numberRun inp (inp.bytes.size - (d0 + ds.length + 1)) (d0 + ds.length + 1) := by
      split at hs1
      · simp only [List.cons.injEq] at hs1
        exact ⟨hs1.1.symm, hs1.2⟩
      · cases hs1
    obtain ⟨hdot1, rfl⟩ := hdot
    obtain ⟨ds2, htd2', hdig2, hlen2, hfrac⟩ :=
      scan_frac inp (inp.bytes.size - (d0 + ds.length + 1)) (d0 + ds.length + 1)
        (digs1, trunc1, fe1) (by omega) (by omega)
    rw [htd2] at htd2'
    simp only [Prod.mk.injEq] at htd2'
    obtain ⟨rfl, hs2⟩ := htd2'
    rw [show inp.bytes.size - (d0 + ds.length + 1) - fr.length =
      inp.bytes.size - (d0 + ds.length + 1 + fr.length) by omega] at hs2
    have hinv2 := inv_foldF (fr.map digitVal) (digits_lt hdig2) _ 0 _ _ hinv1
    generalize hst2 : (fr.map digitVal).foldl stepF (digs1, trunc1, fe1) = st2 at hfrac hinv2
    obtain ⟨digs2, trunc2, fe2⟩ := st2
    simp only at hfrac
    have hfb : fbParse inp p =
        fbExpTail inp (d0 + ds.length + 1 + fr.length) (digs2, trunc2, fe2) := by
      simp only [fbParse, fbExpTail, hd0, hint, hA, if_false, hdot1, hfrac]
      rfl
    rw [hfb]
    refine ⟨fr.length, ds.length + fr.length, (digs2, trunc2, fe2), e,
      by simpa [val] using hinv2, by omega, by omega, by simpa using hexp, ?_⟩
    apply expTail_spec inp _ _ e rest (by omega)
    rw [← hs2]; exact hex

end SimdJson.Proofs.Fallback
