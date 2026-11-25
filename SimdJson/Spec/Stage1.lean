/-!
# `simdjson` Stage 1 Reference Specification

Simple, byte-by-byte reference specifications for:
1. 64-bit `prefixXor` (quote bitmask → in-string bitmask, computed via `PMULL`),
2. Structural character / pseudo-structural token indexing (matching `simdjson` Stage 1),
   both the in-string-only escape variant (`stage1Index`) and the global backslash-escape
   variant (`stage1IndexGlobal`, matching upstream `simdjson` and our AArch64 kernel),
   plus the 64-byte block step (`stage1BlockStep`),
3. The 24 KB bitmask-flattening lookup table (`stage1LutWord`),
4. RFC 3629 UTF-8 validation (`isValidUtf8`).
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

/-- Single-byte transition of the in-string-only escape scanner. -/
def stage1StepInStr (st : Stage1State) (b : UInt8) : Bool × Stage1State :=
  if st.inString then
    if st.escaped then
      (false, { st with escaped := false })
    else if b == 0x5c then -- '\\'
      (false, { st with escaped := true })
    else if b == 0x22 then -- '"'
      (true, { st with inString := false })
    else
      (false, st)
  else
    if b == 0x22 then -- '"'
      (true, { inString := true, escaped := false, prevWasScalar := false })
    else if isStructuralOp b then
      (true, { st with prevWasScalar := false })
    else if isWhitespace b then
      (false, { st with prevWasScalar := false })
    else
      (!st.prevWasScalar, { st with prevWasScalar := true })

/-- Single-byte transition of the global backslash-escape scanner (matching our promoted
    AArch64 Stage 1 kernel, which emits both opening and closing unescaped quotes so Stage 2
    knows every string's exact length in O(1)).
    Agrees identically with `stage1StepInStr` whenever `'\\'` never appears outside strings
    (in particular, on all valid RFC 8259 JSON documents). -/
def stage1StepGlobal (st : Stage1State) (b : UInt8) : Bool × Stage1State :=
  let nextEsc := !st.escaped && (b == 0x5c)
  let realQ := (b == 0x22) && !st.escaped
  if st.inString then
    (realQ, { inString := !realQ, escaped := nextEsc, prevWasScalar := false })
  else
    if realQ then
      (true, { inString := true, escaped := nextEsc, prevWasScalar := false })
    else if isStructuralOp b then
      (true, { inString := false, escaped := nextEsc, prevWasScalar := false })
    else if isWhitespace b then
      (false, { inString := false, escaped := nextEsc, prevWasScalar := false })
    else
      (!st.prevWasScalar, { inString := false, escaped := nextEsc, prevWasScalar := true })

/-- Reference byte-by-byte Stage 1 structural indexer (in-string-only escape).
    Emits the byte offset of every structural operator (`{}[]:,`), opening and closing quote (`"`),
    and start of every pseudo-scalar token (numbers, `true`, `false`, `null`, etc.)
    outside of string literals. -/
def stage1Index (input : ByteArray) : Stage1Result := Id.run do
  let mut st : Stage1State := {}
  let mut out : Array Nat := #[]
  for i in [:input.size] do
    let (emit, st') := stage1StepInStr st (input.get! i)
    if emit then out := out.push i
    st := st'
  return { indices := out, unclosedString := st.inString }

/-- Reference byte-by-byte Stage 1 structural indexer with global backslash-escape tracking
    (exact specification of our promoted AArch64 Stage 1 kernel). -/
def stage1IndexGlobal (input : ByteArray) : Stage1Result := Id.run do
  let mut st : Stage1State := {}
  let mut out : Array Nat := #[]
  for i in [:input.size] do
    let (emit, st') := stage1StepGlobal st (input.get! i)
    if emit then out := out.push i
    st := st'
  return { indices := out, unclosedString := st.inString }

/-- Sequential 64-byte block specification: runs `stage1StepGlobal` for `i = 0..63`
    and packs the emitted bits into a `BitVec 64` alongside the final `Stage1State`. -/
def stage1BlockStep (bytes : Fin 64 → UInt8) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  (List.finRange 64).foldl
    (fun (acc : BitVec 64 × Stage1State) (i : Fin 64) =>
      let (emit, st') := stage1StepGlobal acc.2 (bytes i)
      let mask' := if emit then acc.1 ||| (1#64 <<< i.val) else acc.1
      (mask', st'))
    (0#64, st0)

/-- 64-bit backslash bitmask of a 64-byte block: bit `i` is `1` iff `bytes i == 0x5c` (`'\\'`). -/
def blockBsMask (bytes : Fin 64 → UInt8) : BitVec 64 :=
  (List.finRange 64).foldl
    (fun (acc : BitVec 64) (i : Fin 64) =>
      if bytes i == 0x5c then acc ||| (1#64 <<< i.val) else acc)
    0#64

/-- The `b`-th 64-bit word of the per-block backslash bitmap of `input`:
    bit `j` (`0 ≤ j < 64`) is `1` iff `64 * b + j < input.size` and `input[64 * b + j] == '\\'`. -/
def bsBitmapWord (input : ByteArray) (b : Nat) : BitVec 64 :=
  blockBsMask (fun j => if h : 64 * b + j.val < input.size then input.get! (64 * b + j.val) else 0x20)

/-- Byte offset of the first 64-byte block of `input` that contains a backslash (`'\\'`),
    or `0xffffffffffffffff` (`-1`) if `input` contains no backslash. -/
def firstBsBlockOffset (input : ByteArray) : BitVec 64 :=
  match (List.range input.size).find? (fun i => input.get! i == 0x5c) with
  | some i => BitVec.ofNat 64 (64 * (i / 64))
  | none   => BitVec.ofInt 64 (-1)

/-- Pack `Stage1State` into the 3-bit state word used by `_simdjson_stage1_block`:
    bit 0 = `escaped`, bit 1 = `inString`, bit 2 = `prevWasScalar`. -/
def packStage1State (st : Stage1State) : BitVec 64 :=
  (if st.escaped then 1#64 else 0#64) |||
  (if st.inString then 2#64 else 0#64) |||
  (if st.prevWasScalar then 4#64 else 0#64)

/-- Ascending list of set bit positions in an 8-bit mask `m`. -/
def bitsOfByte (m : BitVec 8) : List Nat :=
  (List.range 8).filter (fun b => m.getLsbD b)

/-- Ascending list of set bit positions in a 64-bit mask `m`. -/
def bitsOfU64 (m : BitVec 64) : List Nat :=
  (List.range 64).filter (fun b => m.getLsbD b)

/-- Exact specification of the 6,144 `uint32_t` words (24,576 bytes) in the Stage 1
    bitmask-flattening LUT initialized by `simdjson_stage1_init_lut`:
    - `idx < 4096`: 4 copies `c = idx / 1024`, mask `m = (idx % 1024) / 4`, lane `j = idx % 4`,
      value `(bitsOfByte m)[j]?.getD 0 + 8 * c`
    - `4096 ≤ idx < 6144`: dense table, mask `m = (idx - 4096) / 8`, lane `j = (idx - 4096) % 8`,
      value `(bitsOfByte m)[j]?.getD 0`. -/
def stage1LutWord (idx : Nat) : BitVec 32 :=
  if idx < 4096 then
    let c := idx / 1024
    let rem := idx % 1024
    let m := BitVec.ofNat 8 (rem / 4)
    let j := rem % 4
    let b := (bitsOfByte m)[j]?.getD 0
    BitVec.ofNat 32 (b + 8 * c)
  else if idx < 6144 then
    let d := idx - 4096
    let m := BitVec.ofNat 8 (d / 8)
    let j := d % 8
    let b := (bitsOfByte m)[j]?.getD 0
    BitVec.ofNat 32 b
  else
    0#32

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
