/-!
# `simdjson` Stage 1 Reference Specification

Simple, byte-by-byte reference specifications for:
1. 64-bit `prefixXor` (quote bitmask → in-string bitmask, computed via `PMULL`),
2. Structural character / pseudo-structural token indexing (matching `simdjson` Stage 1),
3. RFC 3629 UTF-8 validation.
-/

namespace SimdJson.Spec

/-- Reference specification of 64-bit prefix XOR:
    bit `i` of `prefixXor m` is the XOR of bits `0..i` of `m`. -/
def prefixXor (m : BitVec 64) : BitVec 64 :=
  let m := m ^^^ (m <<< 1)
  let m := m ^^^ (m <<< 2)
  let m := m ^^^ (m <<< 4)
  let m := m ^^^ (m <<< 8)
  let m := m ^^^ (m <<< 16)
  m ^^^ (m <<< 32)

/-- Equivalent bit-by-bit definition of `prefixXor` via explicit prefix parity. -/
def prefixXorBit (m : BitVec 64) (i : Nat) : Bool :=
  (List.range (i + 1)).foldl (fun acc j => xor acc (m.getLsbD j)) false

/-- JSON structural characters (outside strings): `{ } [ ] : ,`. -/
def isStructuralOp (b : UInt8) : Bool :=
  b == 0x7b || b == 0x7d || b == 0x5b || b == 0x5d || b == 0x3a || b == 0x2c

/-- RFC 8259 JSON whitespace: space, tab, LF, CR. -/
def isWhitespace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

/-- State of the byte-by-byte Stage 1 structural scanner. -/
structure Stage1State where
  inString : Bool := false
  escaped : Bool := false
  prevWasScalar : Bool := false
  deriving DecidableEq, Repr

/-- Output of Stage 1 structural indexing. -/
structure Stage1Result where
  indices : Array Nat
  unclosedString : Bool
  deriving DecidableEq, Repr

/-- Reference byte-by-byte `simdjson` Stage 1 structural indexer.
    Emits the byte offset of every structural operator (`{}[]:,`), opening quote (`"`),
    and start of every pseudo-scalar token (numbers, `true`, `false`, `null`, etc.)
    outside of string literals. -/
def stage1Index (input : ByteArray) : Stage1Result := Id.run do
  let mut st : Stage1State := {}
  let mut out : Array Nat := #[]
  for i in [:input.size] do
    let b := input.get! i
    if st.inString then
      if st.escaped then
        st := { st with escaped := false }
      else if b == 0x5c then -- '\\'
        st := { st with escaped := true }
      else if b == 0x22 then -- '"'
        st := { st with inString := false }
    else
      if b == 0x22 then -- '"'
        out := out.push i
        st := { inString := true, escaped := false, prevWasScalar := false }
      else if isStructuralOp b then
        out := out.push i
        st := { st with prevWasScalar := false }
      else if isWhitespace b then
        st := { st with prevWasScalar := false }
      else
        if !st.prevWasScalar then
          out := out.push i
        st := { st with prevWasScalar := true }
  return { indices := out, unclosedString := st.inString }

/-- RFC 3629 UTF-8 byte-sequence validation (rejects overlongs, surrogates U+D800..U+DFFF,
    and code points > U+10FFFF). -/
def isValidUtf8 (input : ByteArray) : Bool :=
  let n := input.size
  let rec loop (i : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => i >= n
    | fuel' + 1 =>
      if i >= n then true
      else
        let b0 := input.get! i
        if b0 <= 0x7f then
          loop (i + 1) fuel'
        else if 0xc2 <= b0 && b0 <= 0xdf then
          if i + 1 < n then
            let b1 := input.get! (i + 1)
            (0x80 <= b1 && b1 <= 0xbf) && loop (i + 2) fuel'
          else false
        else if b0 == 0xe0 then
          if i + 2 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            (0xa0 <= b1 && b1 <= 0xbf) && (0x80 <= b2 && b2 <= 0xbf) && loop (i + 3) fuel'
          else false
        else if (0xe1 <= b0 && b0 <= 0xec) || (0xee <= b0 && b0 <= 0xef) then
          if i + 2 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            (0x80 <= b1 && b1 <= 0xbf) && (0x80 <= b2 && b2 <= 0xbf) && loop (i + 3) fuel'
          else false
        else if b0 == 0xed then
          if i + 2 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            (0x80 <= b1 && b1 <= 0x9f) && (0x80 <= b2 && b2 <= 0xbf) && loop (i + 3) fuel'
          else false
        else if b0 == 0xf0 then
          if i + 3 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            let b3 := input.get! (i + 3)
            (0x90 <= b1 && b1 <= 0xbf) && (0x80 <= b2 && b2 <= 0xbf) &&
              (0x80 <= b3 && b3 <= 0xbf) && loop (i + 4) fuel'
          else false
        else if 0xf1 <= b0 && b0 <= 0xf3 then
          if i + 3 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            let b3 := input.get! (i + 3)
            (0x80 <= b1 && b1 <= 0xbf) && (0x80 <= b2 && b2 <= 0xbf) &&
              (0x80 <= b3 && b3 <= 0xbf) && loop (i + 4) fuel'
          else false
        else if b0 == 0xf4 then
          if i + 3 < n then
            let b1 := input.get! (i + 1)
            let b2 := input.get! (i + 2)
            let b3 := input.get! (i + 3)
            (0x80 <= b1 && b1 <= 0x8f) && (0x80 <= b2 && b2 <= 0xbf) &&
              (0x80 <= b3 && b3 <= 0xbf) && loop (i + 4) fuel'
          else false
        else false
  loop 0 (n + 1)

end SimdJson.Spec
