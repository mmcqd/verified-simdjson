import SimdJson.Spec.Stage1

/-!
# RFC 8259 JSON Reference Specification (Stage 2)

A small, executable, byte-at-a-time recursive-descent parser that defines what "this byte string
is JSON, and denotes this value" means for the Stage 2 proofs. It follows the grammar of
RFC 8259 section by section:

* §2 `JSON-text = ws value ws`, the six structural characters and whitespace,
* §3 the literals `true`, `false`, `null`,
* §4 objects, §5 arrays,
* §6 numbers (`[ minus ] int [ frac ] [ exp ]`),
* §7 strings, with all escapes decoded,
* §8.1 the text must be UTF-8 (`isValidUtf8`, the RFC 3629 validator of the Stage 1 spec).

Choices where RFC 8259 leaves room (each matches upstream `simdjson`):

* **Unpaired surrogate escapes are rejected.** `\uD800..\uDBFF` must be followed immediately by
  `\uDC00..\uDFFF`; a lone low surrogate is an error. Decoded strings are therefore always
  valid UTF-8.
* **Duplicate object keys are accepted** and kept, in order.
* **Any value may be the document root** (not only arrays and objects).
* **No byte-order mark** and nothing but whitespace after the value.
* **No depth limit and no number range limit here.** Numbers are kept exactly as written
  (`JsonNumber`); limits imposed by an implementation are stated in its theorem
  (`Json.depth`, `JsonNumber` bounds), not baked into the grammar.
-/

namespace SimdJson.Spec

/-! ## Values -/

/-- A JSON number exactly as written (RFC 8259 §6): its value is
    `(-1)^negative * mantissa * 10^exponent`. All integer and fraction digits form `mantissa`;
    `exponent` is the written exponent minus the number of fraction digits. `negative` is kept
    separately so that `-0` is distinguishable from `0`.

    `integral` records one fact about the spelling that the value does not determine: the number
    was written as a bare integer, `[ minus ] int`, with neither a fraction nor an exponent
    (then `exponent = 0`). RFC 8259 gives it no meaning, but every JSON library that
    distinguishes integers from floating-point numbers decides by exactly this: `10` is an
    integer, while `10.0`, `1e1` and `10e0` are not. -/
structure JsonNumber where
  negative : Bool
  mantissa : Nat
  exponent : Int
  integral : Bool
  deriving DecidableEq, Repr

/-- A JSON value. Strings (and object keys) are the UTF-8 encoding of the string's code points
    after all escapes have been decoded. Object members keep their order and duplicates. -/
inductive Json where
  | null
  | bool (value : Bool)
  | number (value : JsonNumber)
  | string (utf8 : List UInt8)
  | array (elements : List Json)
  | object (members : List (List UInt8 × Json))

instance : Inhabited Json := ⟨.null⟩

mutual
/-- Nesting depth: `0` for scalars, `1` for `[]` and `{}`, one more per level of nesting. -/
def Json.depth : Json → Nat
  | .array elements => 1 + Json.depthOfElements elements
  | .object members => 1 + Json.depthOfMembers members
  | _ => 0
/-- Maximum depth among array elements. -/
def Json.depthOfElements : List Json → Nat
  | [] => 0
  | v :: vs => max v.depth (Json.depthOfElements vs)
/-- Maximum depth among object member values. -/
def Json.depthOfMembers : List (List UInt8 × Json) → Nat
  | [] => 0
  | (_, v) :: ms => max v.depth (Json.depthOfMembers ms)
end

/-! ## Lexical helpers -/

/-- Skip RFC 8259 whitespace (space, tab, LF, CR). -/
def skipWs : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isWhitespace b then skipWs rest else b :: rest

/-- ASCII decimal digit `0`..`9`. -/
def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- Split off the longest prefix of decimal digits. -/
def takeDigits : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: rest =>
    if isDigit b then
      let (digits, remaining) := takeDigits rest
      (b :: digits, remaining)
    else ([], b :: rest)

/-- Value of a string of ASCII decimal digits. -/
def decimalValue (digits : List UInt8) : Nat :=
  digits.foldl (fun acc d => 10 * acc + (d.toNat - 0x30)) 0

/-- If `s` starts with the bytes `literal`, the rest of `s`. -/
def dropPrefix (literal : List UInt8) (s : List UInt8) : Option (List UInt8) :=
  if literal.isPrefixOf s then some (s.drop literal.length) else none

/-! ## Numbers (RFC 8259 §6) -/

/-- `frac = decimal-point 1*DIGIT`, optional: the fraction digits (possibly none). -/
def parseFraction (s : List UInt8) : Option (List UInt8 × List UInt8) :=
  match s with
  | b :: rest =>
    if b == 0x2e then                                   -- '.'
      let (digits, remaining) := takeDigits rest
      if digits.isEmpty then none else some (digits, remaining)
    else some ([], s)
  | [] => some ([], s)

/-- `exp = e [ minus / plus ] 1*DIGIT`, optional: the exponent (`0` if absent). -/
def parseExponent (s : List UInt8) : Option (Int × List UInt8) :=
  match s with
  | b :: rest =>
    if b == 0x65 || b == 0x45 then                      -- 'e' 'E'
      let (negative, rest) :=
        match rest with
        | c :: rest' =>
          if c == 0x2d then (true, rest')               -- '-'
          else if c == 0x2b then (false, rest')         -- '+'
          else (false, rest)
        | [] => (false, rest)
      let (digits, remaining) := takeDigits rest
      if digits.isEmpty then none
      else some (if negative then -(decimalValue digits : Int) else decimalValue digits, remaining)
    else some (0, s)
  | [] => some (0, s)

/-- Does an exponent part start here (`e` or `E`)? -/
def startsExponent : List UInt8 → Bool
  | b :: _ => b == 0x65 || b == 0x45
  | [] => false

/-- `number = [ minus ] int [ frac ] [ exp ]` with `int = zero / ( digit1-9 *DIGIT )`.
    Returns the number and the unconsumed input. -/
def parseNumber (s : List UInt8) : Option (JsonNumber × List UInt8) :=
  let (negative, s) :=
    match s with
    | b :: rest => if b == 0x2d then (true, rest) else (false, s)   -- '-'
    | [] => (false, s)
  let (intDigits, s) := takeDigits s
  match intDigits with
  | [] => none                                           -- at least one digit
  | first :: more =>
    if first == 0x30 && !more.isEmpty then none          -- no leading zeros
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

/-! ## Strings (RFC 8259 §7) -/

/-- Value of one hexadecimal digit (either case). -/
def hexDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- Value of four hexadecimal digits. -/
def hex4 (a b c d : UInt8) : Option Nat := do
  let a ← hexDigit a
  let b ← hexDigit b
  let c ← hexDigit c
  let d ← hexDigit d
  pure (((a * 16 + b) * 16 + c) * 16 + d)

/-- UTF-8 encoding of a Unicode scalar value (RFC 3629 §3). -/
def utf8Encode (cp : Nat) : List UInt8 :=
  if cp < 0x80 then [cp.toUInt8]
  else if cp < 0x800 then [(0xC0 + cp / 0x40).toUInt8, (0x80 + cp % 0x40).toUInt8]
  else if cp < 0x10000 then
    [(0xE0 + cp / 0x1000).toUInt8, (0x80 + cp / 0x40 % 0x40).toUInt8, (0x80 + cp % 0x40).toUInt8]
  else
    [(0xF0 + cp / 0x40000).toUInt8, (0x80 + cp / 0x1000 % 0x40).toUInt8,
     (0x80 + cp / 0x40 % 0x40).toUInt8, (0x80 + cp % 0x40).toUInt8]

/-- The two-character escapes: the byte denoted by `\x`, for `x` in `" \ / b f n r t`. -/
def simpleEscape (x : UInt8) : Option UInt8 :=
  if x == 0x22 then some 0x22          -- \"  quotation mark
  else if x == 0x5c then some 0x5c     -- \\  reverse solidus
  else if x == 0x2f then some 0x2f     -- \/  solidus
  else if x == 0x62 then some 0x08     -- \b  backspace
  else if x == 0x66 then some 0x0c     -- \f  form feed
  else if x == 0x6e then some 0x0a     -- \n  line feed
  else if x == 0x72 then some 0x0d     -- \r  carriage return
  else if x == 0x74 then some 0x09     -- \t  tab
  else none

/-- Prepend decoded bytes to the result of parsing the rest of a string. -/
def prependDecoded (decoded : List UInt8) (r : Option (List UInt8 × List UInt8)) :
    Option (List UInt8 × List UInt8) :=
  r.map (fun (content, remaining) => (decoded ++ content, remaining))

/-- The rest of a string after its opening quote: the decoded content and the input after the
    closing quote. Unescaped bytes must be `≥ 0x20` and are copied (so with the whole text being
    UTF-8 they are whole UTF-8 sequences); `\uXXXX` is decoded to UTF-8, combining a surrogate
    pair into one code point and rejecting unpaired surrogates. -/
def parseStringBody : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none                                                  -- unterminated
  | b :: rest =>
    if b == 0x22 then some ([], rest)                           -- closing quote
    else if b < 0x20 then none                                  -- unescaped control character
    else if b != 0x5c then prependDecoded [b] (parseStringBody rest)
    else
      match rest with                                           -- after a backslash
      | [] => none
      | x :: afterEscape =>
        if x != 0x75 then                                       -- not \u
          match simpleEscape x with
          | none => none
          | some c => prependDecoded [c] (parseStringBody afterEscape)
        else
          match afterEscape with
          | h1 :: h2 :: h3 :: h4 :: afterHex =>
            match hex4 h1 h2 h3 h4 with
            | none => none
            | some unit =>
              if unit < 0xD800 || 0xE000 ≤ unit then            -- a scalar value by itself
                prependDecoded (utf8Encode unit) (parseStringBody afterHex)
              else if 0xDC00 ≤ unit then none                   -- lone low surrogate
              else
                match afterHex with                             -- high surrogate: need \uDC00..DFFF
                | bs :: u :: l1 :: l2 :: l3 :: l4 :: afterPair =>
                  if bs == 0x5c && u == 0x75 then
                    match hex4 l1 l2 l3 l4 with
                    | none => none
                    | some low =>
                      if 0xDC00 ≤ low && low < 0xE000 then
                        prependDecoded
                          (utf8Encode (0x10000 + (unit - 0xD800) * 0x400 + (low - 0xDC00)))
                          (parseStringBody afterPair)
                      else none
                  else none
                | _ => none
          | _ => none

/-! ## Values (RFC 8259 §3, §4, §5) -/

mutual
/-- `value`, starting at its first byte (no leading whitespace). Returns the value and the
    unconsumed input. `fuel` bounds the recursion; see `parseJson`. -/
def parseValue : Nat → List UInt8 → Option (Json × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | [] => none
    | b :: rest =>
      if b == 0x7b then                                         -- '{'  object
        match skipWs rest with
        | [] => none
        | c :: rest' =>
          if c == 0x7d then some (.object [], rest')            -- '}'
          else (parseMembers fuel (c :: rest')).map (fun (ms, r) => (.object ms, r))
      else if b == 0x5b then                                    -- '['  array
        match skipWs rest with
        | [] => none
        | c :: rest' =>
          if c == 0x5d then some (.array [], rest')             -- ']'
          else (parseElements fuel (c :: rest')).map (fun (vs, r) => (.array vs, r))
      else if b == 0x22 then                                    -- '"'  string
        (parseStringBody rest).map (fun (content, r) => (.string content, r))
      else if b == 0x74 then                                    -- true
        (dropPrefix [0x72, 0x75, 0x65] rest).map (fun r => (.bool true, r))
      else if b == 0x66 then                                    -- false
        (dropPrefix [0x61, 0x6c, 0x73, 0x65] rest).map (fun r => (.bool false, r))
      else if b == 0x6e then                                    -- null
        (dropPrefix [0x75, 0x6c, 0x6c] rest).map (fun r => (.null, r))
      else
        (parseNumber s).map (fun (n, r) => (.number n, r))

/-- `value *( ws "," ws value ) ws "]"`: the elements of a non-empty array, starting at the
    first element, through the closing bracket. -/
def parseElements : Nat → List UInt8 → Option (List Json × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    match parseValue fuel s with
    | none => none
    | some (v, s) =>
      match skipWs s with
      | [] => none
      | c :: rest =>
        if c == 0x5d then some ([v], rest)                      -- ']'
        else if c == 0x2c then                                  -- ','
          (parseElements fuel (skipWs rest)).map (fun (vs, r) => (v :: vs, r))
        else none

/-- `member *( ws "," ws member ) ws "}"` with `member = string ws ":" ws value`: the members of
    a non-empty object, starting at the first key's opening quote, through the closing brace. -/
def parseMembers : Nat → List UInt8 → Option (List (List UInt8 × Json) × List UInt8)
  | 0, _ => none
  | fuel + 1, s =>
    match s with
    | [] => none
    | q :: rest =>
      if q != 0x22 then none                                    -- key must be a string
      else
        match parseStringBody rest with
        | none => none
        | some (key, s) =>
          match skipWs s with
          | [] => none
          | c :: rest =>
            if c != 0x3a then none                              -- ':'
            else
              match parseValue fuel (skipWs rest) with
              | none => none
              | some (v, s) =>
                match skipWs s with
                | [] => none
                | d :: rest =>
                  if d == 0x7d then some ([(key, v)], rest)     -- '}'
                  else if d == 0x2c then                        -- ','
                    (parseMembers fuel (skipWs rest)).map (fun (ms, r) => ((key, v) :: ms, r))
                  else none
end

/-! ## Documents (RFC 8259 §2, §8.1) -/

/-- Recursion budget that is enough for any text of `size` bytes: every call of `parseValue`
    consumes at least one byte, and `parseElements` / `parseMembers` make at most one call per
    value. -/
def parseFuel (size : Nat) : Nat := 2 * size + 2

/-- **The reference parser.** `JSON-text = ws value ws` over a UTF-8 text: the value denoted by
    `input`, or `none` if `input` is not a JSON text. -/
def parseJson (input : ByteArray) : Option Json :=
  if isValidUtf8 input then
    match parseValue (parseFuel input.size) (skipWs input.data.toList) with
    | some (value, rest) => if (skipWs rest).isEmpty then some value else none
    | none => none
  else none

/-- `input` is a JSON text (RFC 8259). -/
def isValidJson (input : ByteArray) : Bool := (parseJson input).isSome

end SimdJson.Spec
