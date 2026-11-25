import SimdJson.Spec.Json

/-!
# The tape: how Stage 2 hands back its answer

**This file is not part of the specification of JSON.** What a JSON text means is defined once,
in `SimdJson.Spec.Json`, by `parseJson : ByteArray → Option Json`, which knows nothing about
tapes, indices or kernels.

But a machine-code routine cannot return a Lean `Json` value: it leaves 64-bit words in memory.
So the correctness theorem has to say how to read those words, just as the Stage 1 theorem says
its output buffer holds the structural indices as 32-bit integers. This file is that reading
rule and nothing else: `decodeTape` rebuilds the `Json` value a tape stands for, and
`TapeImage.Holds` says a tape stands for a given value. The Stage 2 theorem is then

  *the kernel succeeds exactly when `parseJson input` is some value, and then its output holds
  that value.*

Anyone relying on the theorem needs `parseJson` (what was promised) and this file (where to find
it). A different kernel with a different output layout would keep the first and replace the
second.

## Format

Every word carries a tag in its top byte (an ASCII character) and a 56-bit payload below it.

| tag            | words | payload / second word                                              |
|----------------|-------|--------------------------------------------------------------------|
| `r`            | 1     | first and last word of the tape; payload = `8 * (index of the last word)` |
| `[` `]`        | 1     | array open / close; payload = `8 * (distance between the two words)` |
| `{` `}`        | 1     | object open / close; payload likewise                              |
| `"`            | 1     | string without escapes: `len << 32 | off`, bytes `input[off, off+len)` |
| `e`            | 1     | string with escapes, decoded: `len << 32 | off`, bytes `strbuf[off, off+len)` |
| `S`            | 2     | as `"` for long strings: payload = `off`, second word = `len`      |
| `E`            | 2     | as `e` for long strings: payload = `off`, second word = `len`      |
| `l`            | 2     | integer; second word = its value as a signed 64-bit integer        |
| `u`            | 2     | integer; second word = its value as an unsigned 64-bit integer     |
| `d`            | 2     | any other number, as text: payload = `off`, second word = `len`, the number is the text `input[off, off+len)` |
| `t` `f` `n`    | 1     | `true`, `false`, `null`                                            |

Inside an array the elements follow the open word one after another up to the close word; inside
an object keys (string entries) and values alternate. Strings point into the input (or into the
string buffer) instead of being copied onto the tape, and numbers that are not plain integers are
left as text: turning `3.14` into a `double` is the reader's business, and can be done lazily.

The decoder is strict: links must land on a matching close word with the same payload, entries
must tile the tape exactly, and string and number references must lie inside their buffers. A
tape that decodes is therefore well-formed, so "the output holds the value" also says the tape
can be walked safely.
-/

namespace SimdJson.Format

open SimdJson.Spec

/-- A tape together with the two byte buffers its entries point into. -/
structure TapeImage where
  /-- The tape words, in order. -/
  words : Array UInt64
  /-- The JSON text the tape was built from. -/
  input : ByteArray
  /-- The string buffer: decoded contents of the strings that had escapes. -/
  strbuf : ByteArray

namespace Tape

/-- The tag: the top byte of a tape word. -/
def tag (w : UInt64) : UInt8 := (w >>> 56).toUInt8

/-- The payload: the low 56 bits of a tape word. -/
def payload (w : UInt64) : Nat := w.toNat % 2 ^ 56

/-- The word with tag `t` and payload `p` (`p < 2^56`). -/
def word (t : UInt8) (p : Nat) : UInt64 := UInt64.ofNat (t.toNat * 2 ^ 56 + p)

def tagRoot : UInt8 := 0x72          -- 'r'
def tagArrayOpen : UInt8 := 0x5b     -- '['
def tagArrayClose : UInt8 := 0x5d    -- ']'
def tagObjectOpen : UInt8 := 0x7b    -- '{'
def tagObjectClose : UInt8 := 0x7d   -- '}'
def tagString : UInt8 := 0x22        -- '"'
def tagDecoded : UInt8 := 0x65       -- 'e'
def tagLongString : UInt8 := 0x53    -- 'S'
def tagLongDecoded : UInt8 := 0x45   -- 'E'
def tagInt : UInt8 := 0x6c           -- 'l'
def tagUInt : UInt8 := 0x75          -- 'u'
def tagNumberText : UInt8 := 0x64    -- 'd'
def tagTrue : UInt8 := 0x74          -- 't'
def tagFalse : UInt8 := 0x66         -- 'f'
def tagNull : UInt8 := 0x6e          -- 'n'

/-- The bytes `buffer[off, off+len)`, if they are inside the buffer. -/
def slice (buffer : ByteArray) (off len : Nat) : Option (List UInt8) :=
  if off + len ≤ buffer.size then some ((buffer.data.toList.drop off).take len) else none

/-- The integer a signed 64-bit word denotes, as a `JsonNumber` (exponent `0`). -/
def intNumber (w : UInt64) : JsonNumber :=
  if w.toNat < 2 ^ 63 then { negative := false, mantissa := w.toNat, exponent := 0 }
  else { negative := true, mantissa := 2 ^ 64 - w.toNat, exponent := 0 }

/-- The number written as the text `input[off, off+len)`: the whole text must be one RFC 8259
    number. -/
def textNumber (input : ByteArray) (off len : Nat) : Option JsonNumber :=
  match slice input off len with
  | none => none
  | some text =>
    match parseNumber text with
    | some (number, []) => some number
    | _ => none

/-- A string entry at tape index `i`: the string's bytes and the index after the entry.
    `none` if the word at `i` is not a string entry. -/
def decodeString (t : TapeImage) (i : Nat) : Option (List UInt8 × Nat) :=
  match t.words[i]? with
  | none => none
  | some w =>
    let p := payload w
    if tag w == tagString then (slice t.input (p % 2 ^ 32) (p / 2 ^ 32)).map (·, i + 1)
    else if tag w == tagDecoded then (slice t.strbuf (p % 2 ^ 32) (p / 2 ^ 32)).map (·, i + 1)
    else if tag w == tagLongString then
      match t.words[i + 1]? with
      | none => none
      | some len => (slice t.input p len.toNat).map (·, i + 2)
    else if tag w == tagLongDecoded then
      match t.words[i + 1]? with
      | none => none
      | some len => (slice t.strbuf p len.toNat).map (·, i + 2)
    else none

/-- The index of the close word matching the open word `w` at index `i` (an array if
    `closeTag` is `]`, an object if `}`): the payload is `8 *` the distance, and the word there
    must be the close word with the same payload. -/
def matchingClose (t : TapeImage) (i : Nat) (w : UInt64) (closeTag : UInt8) : Option Nat :=
  let p := payload w
  if p % 8 == 0 && 0 < p then
    let close := i + p / 8
    match t.words[close]? with
    | some c => if c == word closeTag p then some close else none
    | none => none
  else none

mutual
/-- The value whose entry starts at tape index `i`, and the index after it. -/
def decodeValue (t : TapeImage) : Nat → Nat → Option (Json × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    match t.words[i]? with
    | none => none
    | some w =>
      if tag w == tagArrayOpen then
        match matchingClose t i w tagArrayClose with
        | none => none
        | some close => (decodeElements t fuel (i + 1) close).map (fun vs => (.array vs, close + 1))
      else if tag w == tagObjectOpen then
        match matchingClose t i w tagObjectClose with
        | none => none
        | some close => (decodeMembers t fuel (i + 1) close).map (fun ms => (.object ms, close + 1))
      else if tag w == tagTrue then some (.bool true, i + 1)
      else if tag w == tagFalse then some (.bool false, i + 1)
      else if tag w == tagNull then some (.null, i + 1)
      else if tag w == tagInt then
        (t.words[i + 1]?).map (fun v => (.number (intNumber v), i + 2))
      else if tag w == tagUInt then
        (t.words[i + 1]?).map
          (fun v => (.number { negative := false, mantissa := v.toNat, exponent := 0 }, i + 2))
      else if tag w == tagNumberText then
        match t.words[i + 1]? with
        | none => none
        | some len => (textNumber t.input (payload w) len.toNat).map (fun n => (.number n, i + 2))
      else
        (decodeString t i).map (fun (s, next) => (.string s, next))

/-- The array elements laid out from index `i` up to exactly `close`. -/
def decodeElements (t : TapeImage) : Nat → Nat → Nat → Option (List Json)
  | 0, _, _ => none
  | fuel + 1, i, close =>
    if i == close then some []
    else
      match decodeValue t fuel i with
      | none => none
      | some (v, next) =>
        if next ≤ close then (decodeElements t fuel next close).map (v :: ·) else none

/-- The object members (key entry, then value) laid out from index `i` up to exactly `close`. -/
def decodeMembers (t : TapeImage) : Nat → Nat → Nat → Option (List (List UInt8 × Json))
  | 0, _, _ => none
  | fuel + 1, i, close =>
    if i == close then some []
    else
      match decodeString t i with
      | none => none
      | some (key, valueAt) =>
        match decodeValue t fuel valueAt with
        | none => none
        | some (v, next) =>
          if next ≤ close then (decodeMembers t fuel next close).map ((key, v) :: ·) else none
end

end Tape

/-- **How to read a tape.** The tape is `r`, one value, `r`, where both `r` words hold
    `8 * (index of the last word)`; the result is that value. `none` if the tape is malformed. -/
def decodeTape (t : TapeImage) : Option Json :=
  let n := t.words.size
  if n < 3 then none
  else
    let root := Tape.word Tape.tagRoot (8 * (n - 1))
    if t.words[0]? == some root && t.words[n - 1]? == some root then
      match Tape.decodeValue t (2 * n + 2) 1 with
      | some (value, next) => if next == n - 1 then some value else none
      | none => none
    else none

/-- The tape `t` holds the JSON value `value`. -/
def TapeImage.Holds (t : TapeImage) (value : Json) : Prop := decodeTape t = some value

end SimdJson.Format
