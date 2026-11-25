import SimdJson.Spec.Json

/-!
# RFC 8259, as a grammar

`JsonGrammar bytes value` says: the byte string `bytes` is a JSON text and denotes `value`. It
is a relation defined by rules, one per production of the ABNF in RFC 8259, with no parsing
strategy in it: no recursion budget, no "skip whitespace, then look at the next byte". A rule
says what a piece of text may consist of; it does not say how to find the pieces.

| RFC 8259                                                   | here                     |
|------------------------------------------------------------|--------------------------|
| §2 `JSON-text = ws value ws`                               | `JsonText`               |
| §2 `ws`, and `begin-array = ws %x5B ws` and the other five | `Ws`, `Structural`       |
| §3 `value = false / null / true / object / array / number / string` | `Value`         |
| §4 `object = begin-object [ member *( value-separator member ) ] end-object` | `Value.object`, `Members`, `MoreMembers` |
| §5 `array = begin-array [ value *( value-separator value ) ] end-array`      | `Value.array`, `Elements`, `MoreElements` |
| §6 `number = [ minus ] int [ frac ] [ exp ]`               | `Number`                 |
| §7 `string = quotation-mark *char quotation-mark`          | `Str`, `Chars`           |
| §8.1 the text is UTF-8                                     | `Utf8`                   |

Each rule also gives the value denoted: a number is kept exactly as written (`JsonNumber`), a
string is the UTF-8 encoding of its characters after escapes are decoded.

Where RFC 8259 leaves room, the choices are those of `simdjson` (and of `parseJson`, which
`grammar_iff` proves equivalent to this relation): a `\u` escape that is a surrogate must be
half of a pair (so strings are always valid UTF-8); duplicate object names are kept, in order;
any value may be the whole text; no byte-order mark; no limit on depth or on the size of
numbers.

The only definitions this file takes from elsewhere are the types `Json` and `JsonNumber` and
the function `utf8Encode` (RFC 3629 §3), all in `Spec/Json.lean`.
-/

namespace SimdJson.Spec

namespace Grammar

/-! ## UTF-8 (RFC 3629; required by RFC 8259 §8.1) -/

/-- A Unicode scalar value: a code point up to U+10FFFF that is not a surrogate. -/
def IsScalarValue (cp : Nat) : Prop := cp < 0xD800 ∨ (0xE000 ≤ cp ∧ cp < 0x110000)

/-- `bytes` is well-formed UTF-8: the encoding of a sequence of Unicode scalar values. (So no
    overlong forms, no encoded surrogates, nothing above U+10FFFF, no truncated sequence.) -/
def Utf8 (bytes : List UInt8) : Prop :=
  ∃ codePoints : List Nat, (∀ cp ∈ codePoints, IsScalarValue cp) ∧
    bytes = codePoints.flatMap utf8Encode

/-! ## Whitespace and structural characters (§2) -/

/-- `ws = *( %x20 / %x09 / %x0A / %x0D )`. -/
def Ws (s : List UInt8) : Prop := ∀ b ∈ s, b = 0x20 ∨ b = 0x09 ∨ b = 0x0A ∨ b = 0x0D

/-- A structural character with insignificant whitespace on both sides: `ws c ws`. The six are
    `[` `{` `]` `}` `:` `,` (`begin-array`, `begin-object`, `end-array`, `end-object`,
    `name-separator`, `value-separator`). -/
def Structural (c : UInt8) (s : List UInt8) : Prop :=
  ∃ before after : List UInt8, Ws before ∧ Ws after ∧ s = before ++ c :: after

/-! ## Numbers (§6) -/

/-- `1*DIGIT`, and the number the digits spell (most significant first). -/
inductive Digits : List UInt8 → Nat → Prop
  | single (d : Nat) : d < 10 → Digits [UInt8.ofNat (0x30 + d)] d
  | snoc {s : List UInt8} {n : Nat} (d : Nat) :
      Digits s n → d < 10 → Digits (s ++ [UInt8.ofNat (0x30 + d)]) (10 * n + d)

/-- `int = zero / ( digit1-9 *DIGIT )`: digits without a leading zero, unless it is just `0`. -/
def IntPart (s : List UInt8) : Prop :=
  (∃ n, Digits s n) ∧ (s = [0x30] ∨ s.head? ≠ some 0x30)

/-- `[ minus ]`: the text, and whether the minus sign is there. -/
inductive Minus : List UInt8 → Bool → Prop
  | absent : Minus [] false
  | present : Minus [0x2D] true

/-- `[ frac ]` with `frac = decimal-point 1*DIGIT`: the text, and the digits after the point
    (none if there is no fraction). -/
inductive Frac : List UInt8 → List UInt8 → Prop
  | absent : Frac [] []
  | present {digits : List UInt8} {n : Nat} : Digits digits n → Frac (0x2E :: digits) digits

/-- `[ exp ]` with `exp = e [ minus / plus ] 1*DIGIT`: the text, the exponent (`0` if there is
    none) and whether there is one. -/
inductive Exp : List UInt8 → Int → Bool → Prop
  | absent : Exp [] 0 false
  | unsigned {e : UInt8} {digits : List UInt8} {n : Nat} :
      e = 0x65 ∨ e = 0x45 → Digits digits n → Exp (e :: digits) n true
  | plus {e : UInt8} {digits : List UInt8} {n : Nat} :
      e = 0x65 ∨ e = 0x45 → Digits digits n → Exp (e :: 0x2B :: digits) n true
  | minus {e : UInt8} {digits : List UInt8} {n : Nat} :
      e = 0x65 ∨ e = 0x45 → Digits digits n → Exp (e :: 0x2D :: digits) (-(n : Int)) true

/-- `number = [ minus ] int [ frac ] [ exp ]`. The number denoted is
    `(-1)^negative · mantissa · 10^exponent`, where `mantissa` is what the integer and fraction
    digits spell together and `exponent` is the written exponent less the number of fraction
    digits; `integral` records that there is neither a fraction nor an exponent. -/
inductive Number : List UInt8 → JsonNumber → Prop
  | mk {minus int frac exp fracDigits : List UInt8} {negative hasExp : Bool} {mantissa : Nat}
      {e : Int} :
      Minus minus negative → IntPart int → Frac frac fracDigits → Exp exp e hasExp →
      Digits (int ++ fracDigits) mantissa →
      Number (minus ++ int ++ frac ++ exp)
        { negative := negative
          mantissa := mantissa
          exponent := e - fracDigits.length
          integral := fracDigits.isEmpty && !hasExp }

/-! ## Strings (§7) -/

/-- `HEXDIG` (either case) and its value. -/
def HexDigit (b : UInt8) (v : Nat) : Prop :=
  (0x30 ≤ b ∧ b ≤ 0x39 ∧ v = b.toNat - 0x30) ∨
  (0x41 ≤ b ∧ b ≤ 0x46 ∧ v = b.toNat - 0x41 + 10) ∨
  (0x61 ≤ b ∧ b ≤ 0x66 ∧ v = b.toNat - 0x61 + 10)

/-- `4HEXDIG` and its value. -/
inductive Hex4 : List UInt8 → Nat → Prop
  | mk {a b c d : UInt8} {w x y z : Nat} :
      HexDigit a w → HexDigit b x → HexDigit c y → HexDigit d z →
      Hex4 [a, b, c, d] (((w * 16 + x) * 16 + y) * 16 + z)

/-- The two-character escapes: `\x` denotes the byte `c`. -/
inductive Escape : UInt8 → UInt8 → Prop
  | quotationMark : Escape 0x22 0x22     -- \"
  | reverseSolidus : Escape 0x5C 0x5C    -- \\
  | solidus : Escape 0x2F 0x2F           -- \/
  | backspace : Escape 0x62 0x08         -- \b
  | formFeed : Escape 0x66 0x0C          -- \f
  | lineFeed : Escape 0x6E 0x0A          -- \n
  | carriageReturn : Escape 0x72 0x0D    -- \r
  | tab : Escape 0x74 0x09               -- \t

/-- `*char`: what is between the quotation marks, and the string it denotes, as UTF-8.

    * `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`: any character except `"`, `\` and the
      control characters stands for itself. Stated on bytes: a byte that is none of those is
      copied (the text as a whole is UTF-8, so the bytes of a multi-byte character are copied
      together).
    * `\"  \\  \/  \b  \f  \n  \r  \t`.
    * `\uXXXX` for a code point that is not a surrogate.
    * `\uXXXX\uXXXX`, a high surrogate followed by a low surrogate, for a code point above
      U+FFFF. A surrogate escape that is not part of such a pair is not allowed. -/
inductive Chars : List UInt8 → List UInt8 → Prop
  | nil : Chars [] []
  | unescaped {s t : List UInt8} (b : UInt8) :
      0x20 ≤ b → b ≠ 0x22 → b ≠ 0x5C → Chars s t → Chars (b :: s) (b :: t)
  | escape {s t : List UInt8} {x c : UInt8} :
      Escape x c → Chars s t → Chars (0x5C :: x :: s) (c :: t)
  | unicode {s t hex : List UInt8} {cp : Nat} :
      Hex4 hex cp → cp < 0xD800 ∨ 0xE000 ≤ cp → Chars s t →
      Chars (0x5C :: 0x75 :: (hex ++ s)) (utf8Encode cp ++ t)
  | surrogatePair {s t hexHigh hexLow : List UInt8} {high low : Nat} :
      Hex4 hexHigh high → 0xD800 ≤ high → high < 0xDC00 →
      Hex4 hexLow low → 0xDC00 ≤ low → low < 0xE000 → Chars s t →
      Chars (0x5C :: 0x75 :: (hexHigh ++ 0x5C :: 0x75 :: (hexLow ++ s)))
        (utf8Encode (0x10000 + (high - 0xD800) * 0x400 + (low - 0xDC00)) ++ t)

/-- `string = quotation-mark *char quotation-mark`. -/
inductive Str : List UInt8 → List UInt8 → Prop
  | mk {body content : List UInt8} : Chars body content → Str (0x22 :: (body ++ [0x22])) content

/-! ## Values (§3), objects (§4), arrays (§5) -/

mutual
/-- `value = false / null / true / object / array / number / string`. -/
inductive Value : List UInt8 → Json → Prop
  | false : Value [0x66, 0x61, 0x6C, 0x73, 0x65] (.bool false)
  | null : Value [0x6E, 0x75, 0x6C, 0x6C] .null
  | true : Value [0x74, 0x72, 0x75, 0x65] (.bool true)
  /-- `object = begin-object [ member *( value-separator member ) ] end-object`. -/
  | object {open_ inside close : List UInt8} {members : List (List UInt8 × Json)} :
      Structural 0x7B open_ → Members inside members → Structural 0x7D close →
      Value (open_ ++ inside ++ close) (.object members)
  /-- `array = begin-array [ value *( value-separator value ) ] end-array`. -/
  | array {open_ inside close : List UInt8} {elements : List Json} :
      Structural 0x5B open_ → Elements inside elements → Structural 0x5D close →
      Value (open_ ++ inside ++ close) (.array elements)
  | number {s : List UInt8} {n : JsonNumber} : Number s n → Value s (.number n)
  | string {s content : List UInt8} : Str s content → Value s (.string content)

/-- `[ value *( value-separator value ) ]`. -/
inductive Elements : List UInt8 → List Json → Prop
  | none : Elements [] []
  | some {first rest : List UInt8} {v : Json} {vs : List Json} :
      Value first v → MoreElements rest vs → Elements (first ++ rest) (v :: vs)

/-- `*( value-separator value )`. -/
inductive MoreElements : List UInt8 → List Json → Prop
  | nil : MoreElements [] []
  | cons {comma next rest : List UInt8} {v : Json} {vs : List Json} :
      Structural 0x2C comma → Value next v → MoreElements rest vs →
      MoreElements (comma ++ next ++ rest) (v :: vs)

/-- `[ member *( value-separator member ) ]` with `member = string name-separator value`. -/
inductive Members : List UInt8 → List (List UInt8 × Json) → Prop
  | none : Members [] []
  | some {name colon value rest : List UInt8} {key : List UInt8} {v : Json}
      {ms : List (List UInt8 × Json)} :
      Str name key → Structural 0x3A colon → Value value v → MoreMembers rest ms →
      Members (name ++ colon ++ value ++ rest) ((key, v) :: ms)

/-- `*( value-separator member )`. -/
inductive MoreMembers : List UInt8 → List (List UInt8 × Json) → Prop
  | nil : MoreMembers [] []
  | cons {comma name colon value rest : List UInt8} {key : List UInt8} {v : Json}
      {ms : List (List UInt8 × Json)} :
      Structural 0x2C comma → Str name key → Structural 0x3A colon → Value value v →
      MoreMembers rest ms →
      MoreMembers (comma ++ name ++ colon ++ value ++ rest) ((key, v) :: ms)
end

/-- `JSON-text = ws value ws`. -/
def JsonText (s : List UInt8) (value : Json) : Prop :=
  ∃ before text after : List UInt8, Ws before ∧ Value text value ∧ Ws after ∧
    s = before ++ text ++ after

end Grammar

/-- **`bytes` is a JSON text (RFC 8259) and denotes `value`**: it is UTF-8 (§8.1) and it is
    `ws value ws` (§2). -/
structure JsonGrammar (bytes : List UInt8) (value : Json) : Prop where
  utf8 : Grammar.Utf8 bytes
  text : Grammar.JsonText bytes value

end SimdJson.Spec
