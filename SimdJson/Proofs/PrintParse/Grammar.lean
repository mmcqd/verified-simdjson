import SimdJson.Format.Print

/-!
# The printed text is derived by the grammar

`unDom v` is the `Json` value that `printValue v` denotes (numbers as written), and
`value_print : Grammar.Value (printValue v) (unDom v)`.
-/

namespace SimdJson.Proofs.PrintParse

open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Format

/-! ## What the text denotes -/

/-- The fields of a double, as `printDouble` computes them. -/
def dblE (bits : UInt64) : Nat := bits.toNat / 2 ^ 52 % 2 ^ 11
def dblF (bits : UInt64) : Nat := bits.toNat % 2 ^ 52
def dblS (bits : UInt64) : Nat := if dblE bits = 0 then dblF bits else 2 ^ 52 + dblF bits
def dblK (bits : UInt64) : Int := if dblE bits = 0 then -1074 else (dblE bits : Int) - 1075
def dblSign (bits : UInt64) : Bool := decide (bits.toNat / 2 ^ 63 = 1)
/-- The integer `printDouble` writes before the `e`. -/
def dblMant (bits : UInt64) : Nat :=
  if 0 ≤ dblK bits then dblS bits * 2 ^ (dblK bits).toNat else dblS bits * 5 ^ (-dblK bits).toNat
/-- The exponent `printDouble` writes after the `e`. -/
def dblExp (bits : UInt64) : Int := if 0 ≤ dblK bits then 0 else dblK bits

/-- The number a printed `DomNumber` denotes. -/
def unNum : DomNumber → JsonNumber
  | .int v => ⟨decide (v < 0), v.natAbs, 0, true⟩
  | .uint v => ⟨false, v, 0, true⟩
  | .double bits => ⟨dblSign bits, dblMant bits, dblExp bits, false⟩

mutual
/-- The `Json` value a printed `DomValue` denotes. -/
def unDom : DomValue → Json
  | .null => .null
  | .bool b => .bool b
  | .number n => .number (unNum n)
  | .string s => .string s
  | .array vs => .array (unDomElems vs)
  | .object ms => .object (unDomMembers ms)
def unDomElems : List DomValue → List Json
  | [] => []
  | v :: vs => unDom v :: unDomElems vs
def unDomMembers : List (List UInt8 × DomValue) → List (List UInt8 × Json)
  | [] => []
  | (k, v) :: ms => (k, unDom v) :: unDomMembers ms
end

/-! ## Digits -/

theorem natDigits_lt (n : Nat) (h : n < 10) : natDigits n = [UInt8.ofNat (0x30 + n)] := by
  rw [natDigits.eq_1]; simp [h]

theorem natDigits_ge (n : Nat) (h : ¬ n < 10) :
    natDigits n = natDigits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)] := by
  rw [natDigits.eq_1]; simp [h]

theorem digits_natDigits (n : Nat) : Digits (natDigits n) n := by
  by_cases h : n < 10
  · rw [natDigits_lt n h]; exact Digits.single n h
  · rw [natDigits_ge n h]
    have := Digits.snoc (n % 10) (digits_natDigits (n / 10)) (Nat.mod_lt _ (by omega))
    rwa [Nat.div_add_mod] at this
termination_by n
decreasing_by omega

theorem natDigits_head (n : Nat) (hn : 0 < n) :
    ∃ d rest, natDigits n = UInt8.ofNat (0x30 + d) :: rest ∧ 1 ≤ d ∧ d < 10 := by
  by_cases h : n < 10
  · exact ⟨n, [], natDigits_lt n h, hn, h⟩
  · obtain ⟨d, rest, he, h1, h2⟩ := natDigits_head (n / 10) (by omega)
    refine ⟨d, rest ++ [UInt8.ofNat (0x30 + n % 10)], ?_, h1, h2⟩
    rw [natDigits_ge n h, he]; rfl
termination_by n
decreasing_by omega

theorem intPart_natDigits (n : Nat) : IntPart (natDigits n) := by
  refine ⟨⟨n, digits_natDigits n⟩, ?_⟩
  by_cases h : n = 0
  · left; subst h; rw [natDigits_lt 0 (by decide)]; rfl
  · right
    obtain ⟨d, rest, he, h1, h2⟩ := natDigits_head n (by omega)
    rw [he]
    intro hc
    simp only [List.head?_cons, Option.some.injEq] at hc
    have := congrArg UInt8.toNat hc
    simp only [UInt8.toNat_ofNat'] at this
    have : (0x30 : UInt8).toNat = 0x30 := rfl
    omega

theorem natDigits_ascii (n : Nat) : ∀ b ∈ natDigits n, b.toNat < 0x80 := by
  by_cases h : n < 10
  · rw [natDigits_lt n h]; intro b hb
    simp only [List.mem_singleton] at hb; subst hb; simp only [UInt8.toNat_ofNat']; omega
  · rw [natDigits_ge n h]; intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact natDigits_ascii (n / 10) b hb
    · subst hb; simp only [UInt8.toNat_ofNat']; omega
termination_by n
decreasing_by omega

/-! ## Strings -/

theorem hexDigit_char (n : Nat) (h : n < 16) : HexDigit (hexDigitChar n) n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> (unfold HexDigit hexDigitChar; decide)

theorem utf8Encode_small (b : UInt8) (h : b.toNat < 0x80) : utf8Encode b.toNat = [b] := by
  unfold utf8Encode; simp [h]

theorem chars_print (s : List UInt8) : Chars (s.flatMap printByte) s := by
  induction s with
  | nil => exact Chars.nil
  | cons b s ih =>
    rw [List.flatMap_cons]
    by_cases h1 : b = 0x22
    · subst h1; exact Chars.escape Escape.quotationMark ih
    by_cases h2 : b = 0x5C
    · subst h2; exact Chars.escape Escape.reverseSolidus ih
    by_cases h3 : b < 0x20
    · have hb : b.toNat < 32 := UInt8.lt_iff_toNat_lt.mp h3
      have hp : printByte b =
          [0x5C, 0x75, 0x30, 0x30, hexDigitChar (b.toNat / 16), hexDigitChar (b.toNat % 16)] := by
        simp [printByte, h1, h2, h3]
      rw [hp]
      have hd0 : HexDigit 0x30 0 := by unfold HexDigit; decide
      have hx := Hex4.mk hd0 hd0 (hexDigit_char (b.toNat / 16) (by omega))
        (hexDigit_char (b.toNat % 16) (by omega))
      rw [show ((0 * 16 + 0) * 16 + b.toNat / 16) * 16 + b.toNat % 16 = b.toNat by omega] at hx
      have := Chars.unicode hx (Or.inl (by omega)) ih
      rw [utf8Encode_small b (by omega)] at this
      exact this
    · have hp : printByte b = [b] := by simp [printByte, h1, h2, h3]
      rw [hp]
      exact Chars.unescaped b (UInt8.not_lt.mp h3) h1 h2 ih

theorem str_print (s : List UInt8) : Str (printString s) s := Str.mk (chars_print s)

/-! ## Numbers -/

theorem number_mk' {minus int frac exp fd : List UInt8} {neg hasExp : Bool} {mant : Nat}
    {e : Int} {s : List UInt8} {n : JsonNumber}
    (h1 : Minus minus neg) (h2 : IntPart int) (h3 : Frac frac fd) (h4 : Exp exp e hasExp)
    (h5 : Digits (int ++ fd) mant) (hs : s = minus ++ int ++ frac ++ exp)
    (hn : n = { negative := neg, mantissa := mant, exponent := e - fd.length,
                integral := fd.isEmpty && !hasExp }) :
    Number s n := by
  subst hs hn; exact Number.mk h1 h2 h3 h4 h5

theorem minus_ite (p : Bool) : Minus (if p then [0x2D] else []) p := by
  cases p
  · exact Minus.absent
  · exact Minus.present

theorem printDouble_eq (bits : UInt64) : printDouble bits =
    (if dblSign bits then [0x2D] else []) ++
    (if 0 ≤ dblK bits then natDigits (dblMant bits) ++ [0x65, 0x30]
     else natDigits (dblMant bits) ++ [0x65, 0x2D] ++ natDigits (-dblK bits).toNat) := by
  show (if bits.toNat / 2 ^ 63 = 1 then [0x2D] else []) ++
    (if 0 ≤ dblK bits then natDigits (dblS bits * 2 ^ (dblK bits).toNat) ++ [0x65, 0x30]
     else natDigits (dblS bits * 5 ^ (-dblK bits).toNat) ++ [0x65, 0x2D] ++
       natDigits (-dblK bits).toNat) = _
  have hs : (if bits.toNat / 2 ^ 63 = 1 then ([0x2D] : List UInt8) else []) =
      (if dblSign bits then [0x2D] else []) := by
    unfold dblSign; by_cases h : bits.toNat / 2 ^ 63 = 1 <;> simp [h]
  rw [hs]
  by_cases hk : 0 ≤ dblK bits
  · rw [if_pos hk, if_pos hk, dblMant, if_pos hk]
  · rw [if_neg hk, if_neg hk, dblMant, if_neg hk]

theorem number_print (n : DomNumber) : Number (printNumber n) (unNum n) := by
  cases n with
  | int v =>
    exact number_mk' (minus_ite (decide (v < 0))) (intPart_natDigits v.natAbs) Frac.absent
      Exp.absent (by simpa using digits_natDigits v.natAbs)
      (by by_cases h : v < 0 <;> simp [printNumber, h]) (by simp [unNum])
  | uint v =>
    exact number_mk' Minus.absent (intPart_natDigits v) Frac.absent
      Exp.absent (by simpa using digits_natDigits v) (by simp [printNumber]) (by simp [unNum])
  | double bits =>
    by_cases hk : 0 ≤ dblK bits
    · have he : Exp [0x65, 0x30] ((0 : Nat) : Int) true :=
        Exp.unsigned (Or.inl rfl) (Digits.single 0 (by decide))
      exact number_mk' (minus_ite (dblSign bits)) (intPart_natDigits (dblMant bits)) Frac.absent
        he (by simpa using digits_natDigits (dblMant bits))
        (by simp only [printNumber, printDouble_eq, if_pos hk, List.append_nil, List.append_assoc])
        (by simp [unNum, dblExp, hk])
    · have he : Exp ([0x65, 0x2D] ++ natDigits (-dblK bits).toNat)
          (-(((-dblK bits).toNat : Nat) : Int)) true :=
        Exp.minus (Or.inl rfl) (digits_natDigits _)
      exact number_mk' (minus_ite (dblSign bits)) (intPart_natDigits (dblMant bits)) Frac.absent
        he (by simpa using digits_natDigits (dblMant bits))
        (by simp only [printNumber, printDouble_eq, if_neg hk, List.append_nil, List.append_assoc])
        (by simp only [unNum, dblExp, if_neg hk, List.length_nil, List.isEmpty_nil,
                       Bool.not_true, Bool.and_false, JsonNumber.mk.injEq, true_and, and_true]
            omega)

/-! ## Values -/

theorem structural_single (c : UInt8) : Structural c [c] :=
  ⟨[], [], by simp [Ws], by simp [Ws], rfl⟩

mutual
theorem value_print : (v : DomValue) → Value (printValue v) (unDom v)
  | .null => Value.null
  | .bool true => Value.true
  | .bool false => Value.false
  | .number n => by
      simp only [printValue, unDom]; exact Value.number (number_print n)
  | .string s => by
      simp only [printValue, unDom]; exact Value.string (str_print s)
  | .array [] => by
      have := Value.array (structural_single 0x5B) Elements.none (structural_single 0x5D)
      simp only [printValue, unDom, unDomElems]
      exact this
  | .array (v :: vs) => by
      obtain ⟨t, ht, hm⟩ := more_elems_print vs
      have := Value.array (structural_single 0x5B) (Elements.some (value_print v) hm)
        (structural_single 0x5D)
      have e1 : printValue (.array (v :: vs)) = [0x5B] ++ (printValue v ++ t) ++ [0x5D] := by
        simp only [printValue, ht, List.append_assoc, List.cons_append, List.nil_append]
      have e2 : unDom (.array (v :: vs)) = .array (unDom v :: unDomElems vs) := by
        simp only [unDom, unDomElems]
      rw [e1, e2]; exact this
  | .object [] => by
      have := Value.object (structural_single 0x7B) Members.none (structural_single 0x7D)
      simp only [printValue, unDom, unDomMembers]
      exact this
  | .object ((k, v) :: ms) => by
      obtain ⟨t, ht, hm⟩ := more_members_print ms
      have := Value.object (structural_single 0x7B)
        (Members.some (str_print k) (structural_single 0x3A) (value_print v) hm)
        (structural_single 0x7D)
      have e1 : printValue (.object ((k, v) :: ms)) =
          [0x7B] ++ (printString k ++ [0x3A] ++ printValue v ++ t) ++ [0x7D] := by
        simp only [printValue, ht, List.append_assoc, List.cons_append, List.nil_append]
      have e2 : unDom (.object ((k, v) :: ms)) = .object ((k, unDom v) :: unDomMembers ms) := by
        simp only [unDom, unDomMembers]
      rw [e1, e2]; exact this

theorem more_elems_print : (vs : List DomValue) →
    ∃ t, printMoreElements vs = t ++ [0x5D] ∧ MoreElements t (unDomElems vs)
  | [] => ⟨[], by simp only [printMoreElements, List.nil_append], by
      simp only [unDomElems]; exact MoreElements.nil⟩
  | v :: vs => by
      obtain ⟨t, ht, hm⟩ := more_elems_print vs
      refine ⟨[0x2C] ++ printValue v ++ t, ?_, ?_⟩
      · simp only [printMoreElements, ht, List.append_assoc, List.cons_append, List.nil_append]
      · simp only [unDomElems]
        exact MoreElements.cons (structural_single 0x2C) (value_print v) hm

theorem more_members_print : (ms : List (List UInt8 × DomValue)) →
    ∃ t, printMoreMembers ms = t ++ [0x7D] ∧ MoreMembers t (unDomMembers ms)
  | [] => ⟨[], by simp only [printMoreMembers, List.nil_append], by
      simp only [unDomMembers]; exact MoreMembers.nil⟩
  | (k, v) :: ms => by
      obtain ⟨t, ht, hm⟩ := more_members_print ms
      refine ⟨[0x2C] ++ printString k ++ [0x3A] ++ printValue v ++ t, ?_, ?_⟩
      · simp only [printMoreMembers, ht, List.append_assoc, List.cons_append, List.nil_append]
      · simp only [unDomMembers]
        exact MoreMembers.cons (structural_single 0x2C) (str_print k) (structural_single 0x3A)
          (value_print v) hm
end

theorem jsonText_print (v : DomValue) : JsonText (printValue v) (unDom v) :=
  ⟨[], printValue v, [], by simp [Ws], value_print v, by simp [Ws], by simp⟩

end SimdJson.Proofs.PrintParse
