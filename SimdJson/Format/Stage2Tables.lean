import SimdJson.Format.Tape

/-!
# The table block Stage 2 takes

`simdjson_stage2` receives, in its last argument, a pointer to 13,392 bytes of read-only lookup
tables (`bench/exp2/s2_tables.h` fills them at run time). The correctness theorem has to say
what those bytes must be, just as the Stage 1 theorem says what the 24 KB flatten LUT holds.
This file is that requirement: `tableBytes`, defined by formula, entry by entry.

**This file is not part of the specification of JSON** and says nothing about what the kernel
computes; it describes an input the caller must supply. A caller who fills the block with
`s2_tables(true)` satisfies it (`scripts/spec/TablesCheck.lean` compares the two byte for byte).

| bytes           | contents                                                                    |
|-----------------|-----------------------------------------------------------------------------|
| `[0, 256)`      | `valueClass b`: what kind of value starts with byte `b`                     |
| `[256, 512)`    | `terminator b`: `1` if `b` may directly follow a number or literal          |
| `[512, 768)`    | `escapeMap b`: the byte `\b` stands for; `1` for `u`; `0` if not an escape   |
| `[768, 1024)`   | `hexValue b`: value of the hex digit `b`, `0xff` if not one                 |
| `[1024, 1152)`  | `10^0 … 10^15` as binary64 (all exact)                                      |
| `[1152, 1184)`  | zero                                                                        |
| `[1184, 2720)`  | `fastPow5 q` for `-48 ≤ q ≤ 47`, 16 bytes each, at `1952 + 16 q`            |
| `[2720, 13136)` | `powerOfFive128 q` for `-342 ≤ q ≤ 308`, 16 bytes each, at `8192 + 16 q`    |
| `[13136, 13232)`| six 16-byte NEON constants                                                  |
| `[13232, 13392)`| `10^0 … 10^19` as 64-bit integers                                           |

All multi-byte entries are little-endian.
-/

namespace SimdJson.Format.Stage2Tables

/-- Size of the table block in bytes. -/
def size : Nat := 13392

/-! ## Byte classes -/

/-- Value class of the first byte of a value: `1` digit, `2` `"`, `3` `t`, `4` `f`, `5` `n`,
    `6` `[`, `7` `{`, `8` `-`, and `0` for a byte that cannot start a value. -/
def valueClass (b : Nat) : Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then 1
  else if b = 0x22 then 2        -- '"'
  else if b = 0x74 then 3        -- 't'
  else if b = 0x66 then 4        -- 'f'
  else if b = 0x6e then 5        -- 'n'
  else if b = 0x5b then 6        -- '['
  else if b = 0x7b then 7        -- '{'
  else if b = 0x2d then 8        -- '-'
  else 0

/-- `1` for the bytes that may directly follow a number or a literal: the four whitespace
    characters, `,`, `]` and `}`. -/
def terminator (b : Nat) : Nat :=
  if b = 0x20 ∨ b = 0x09 ∨ b = 0x0a ∨ b = 0x0d ∨ b = 0x2c ∨ b = 0x5d ∨ b = 0x7d then 1 else 0

/-- What the escape `\b` decodes to (RFC 8259 §7): the byte itself for `"`, `\`, `/`; the control
    character for `b f n r t`; `1` marks `u` (a `\uXXXX` escape); `0` means `\b` is not an
    escape. -/
def escapeMap (b : Nat) : Nat :=
  if b = 0x22 then 0x22          -- '"'
  else if b = 0x5c then 0x5c     -- '\\'
  else if b = 0x2f then 0x2f     -- '/'
  else if b = 0x62 then 0x08     -- 'b'
  else if b = 0x66 then 0x0c     -- 'f'
  else if b = 0x6e then 0x0a     -- 'n'
  else if b = 0x72 then 0x0d     -- 'r'
  else if b = 0x74 then 0x09     -- 't'
  else if b = 0x75 then 1        -- 'u'
  else 0

/-- Value of a hexadecimal digit, `0xff` for any other byte. -/
def hexValue (b : Nat) : Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then b - 0x30
  else if 0x61 ≤ b ∧ b ≤ 0x66 then b - 0x61 + 10
  else if 0x41 ≤ b ∧ b ≤ 0x46 then b - 0x41 + 10
  else 0xff

/-! ## Powers of ten and five -/

/-- The binary64 bit pattern of `10^k`. For `k ≤ 15` (the entries stored) `10^k < 2^53`, so the
    double is exact. -/
def pow10Double (k : Nat) : Nat := (binary64Bits (10 ^ k) 1).getD 0

/-- Number of bits of `n > 0`. -/
def bitLength (n : Nat) : Nat := Nat.log2 n + 1

/-- The 128-bit normalized approximation of `5^q` used by the Eisel–Lemire algorithm, for
    `-342 ≤ q ≤ 308`; its top bit (bit 127) is always set.
    * `q ≥ 0`: the top 128 bits of `5^q`, i.e. `⌊5^q · 2^(128 - bitLength (5^q))⌋`
      (rounded down);
    * `q < 0`: `⌊2^(bitLength (5^-q) + 127) / 5^-q⌋ + 1`, the reciprocal rounded up. -/
def powerOfFive128 (q : Int) : Nat :=
  if 0 ≤ q then
    let p := 5 ^ q.toNat
    let bl := bitLength p
    if bl ≤ 128 then p * 2 ^ (128 - bl) else p / 2 ^ (bl - 128)
  else
    let p := 5 ^ (-q).toNat
    2 ^ (bitLength p + 127) / p + 1

/-- The entry `(hi, be)` of the small table used by the fast path for `-48 ≤ q ≤ 47`: the high
    64 bits of `powerOfFive128 q`, and the binary exponent bias `⌊217706 q / 2^16⌋ + 1086`
    (`217706 / 2^16 ≈ log₂ 10`). -/
def fastPow5 (q : Int) : Nat × Nat :=
  (powerOfFive128 q / 2 ^ 64, (Int.fdiv (217706 * q) 65536 + 1086).toNat)

/-! ## NEON constants (`v18 … v23`) -/

/-- The six 16-byte constants at `[13136, 13232)`: lane indices `0..15`; lane indices `3..18`;
    a shuffle-control vector; and the multipliers `(10, 1)` per byte pair, `(100, 1)` per 16-bit
    pair, `(10000, 1)` per 32-bit pair that fold ASCII digits into an integer. -/
def neonConstants : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
   2, 236, 1, 236, 0, 236, 236, 236, 0, 0, 0, 0, 0, 0, 0, 0,
   10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1,
   100, 0, 1, 0, 100, 0, 1, 0, 100, 0, 1, 0, 100, 0, 1, 0,
   0x10, 0x27, 0, 0, 1, 0, 0, 0, 0x10, 0x27, 0, 0, 1, 0, 0, 0]

/-! ## The block -/

/-- Byte `k` (little-endian) of the 64-bit word `w`. -/
def wordByte (w k : Nat) : Nat := w / 256 ^ k % 256

/-- Byte `k < 16` of a 16-byte entry holding the two 64-bit words `first`, `second`. -/
def pairByte (first second k : Nat) : Nat :=
  if k < 8 then wordByte first k else wordByte second (k - 8)

/-- Byte `i` of the table block (`0` outside `[0, size)`). -/
def byteAt (i : Nat) : Nat :=
  if i < 256 then valueClass i
  else if i < 512 then terminator (i - 256)
  else if i < 768 then escapeMap (i - 512)
  else if i < 1024 then hexValue (i - 768)
  else if i < 1152 then wordByte (pow10Double ((i - 1024) / 8)) ((i - 1024) % 8)
  else if i < 1184 then 0
  else if i < 2720 then
    let q : Int := ((i - 1184) / 16 : Nat) - 48
    pairByte (fastPow5 q).1 (fastPow5 q).2 ((i - 1184) % 16)
  else if i < 13136 then
    let q : Int := ((i - 2720) / 16 : Nat) - 342
    pairByte (powerOfFive128 q / 2 ^ 64) (powerOfFive128 q % 2 ^ 64) ((i - 2720) % 16)
  else if i < 13232 then neonConstants.getD (i - 13136) 0
  else if i < 13392 then wordByte (10 ^ ((i - 13232) / 8)) ((i - 13232) % 8)
  else 0

/-- **The 13,392 bytes `simdjson_stage2` must be given as its table block.** -/
def tableBytes : List UInt8 := (List.range size).map (fun i => UInt8.ofNat (byteAt i))

end SimdJson.Format.Stage2Tables
