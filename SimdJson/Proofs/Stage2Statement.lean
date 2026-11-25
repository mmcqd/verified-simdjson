import SimdJson.Format.Tape
import SimdJson.Format.Stage2Tables
import SimdJson.Proofs.Stage2Prog
import SimdJson.Proofs.Stage1Bridge
import SimdJson.Proofs.Stage1LoopDefs
import SimdJson.Proofs.FlattenAsm

/-!
# The statement of correctness for `_simdjson_stage2`

This file states, and does not prove, what the machine code of `asm/stage2.S` is to be proved to
do: `Stage2CorrectStatement`. Everything a reader needs in order to rely on the eventual theorem
is here or in the three specification files it refers to:

* `SimdJson.Spec.parseJson` (`Spec/Json.lean`) — what a JSON text denotes;
* `SimdJson.Format.toDom`, `decodeTape`, `Stage2Correct` (`Format/Tape.lean`) — what the kernel
  hands back and how to read it;
* `SimdJson.Format.Stage2Tables.tableBytes` (`Format/Stage2Tables.lean`) — the table block the
  caller must supply.

```c
// C prototype (see the header comment of asm/stage2.S)
int64_t simdjson_stage2(const uint8_t *buf, size_t len, uint32_t *idx, size_t n,
                        uint64_t *tape, uint8_t *strbuf, const uint64_t *ext,
                        const uint8_t *tables);
```

Stage 2 runs on the output of a *successful* Stage 1 (`simdjson_stage1_lut` returned `n ≥ 0`): the
structural indices, the backslash bitmap and `bs_start`, exactly as `Stage1Correct.lean` proves
Stage 1 leaves them. That is a precondition here (`Call.WellFormed`), so the two theorems
compose.

The memory contract (what must be mapped, how large, what is only read) was tested before being
written down: `scripts/spec/guard_check.cpp` runs the kernel with every region placed against
inaccessible guard pages at exactly these sizes.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Bridge (inputBytes)
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)

/-! ## The call -/

/-- One call `simdjson_stage2(buf, len, idx, n, tape, strbuf, ext, tables)`: the JSON text and
    where things live. -/
structure Call where
  /-- The JSON text; `len = input.size`. -/
  input : ByteArray
  /-- The 64 bytes after the input, which must be readable; their contents are arbitrary. -/
  padding : List (BitVec 8)
  /-- Address of the first input byte. -/
  buf : BitVec 64
  /-- Address of Stage 1's index array (`n` entries, then 8 writable entries). -/
  idx : BitVec 64
  /-- Address of the tape (output). -/
  tape : BitVec 64
  /-- Capacity of the tape, in 64-bit words. -/
  tapeCap : Nat
  /-- Address of the string buffer (output). -/
  strbuf : BitVec 64
  /-- Address of the two-word `ext` block Stage 1 filled: bitmap address, `bs_start`. -/
  ext : BitVec 64
  /-- Address of Stage 1's backslash bitmap. -/
  bitmap : BitVec 64
  /-- The bitmap word after the last block's, which must be readable; arbitrary contents. -/
  bitmapPad : BitVec 64
  /-- Address of the 13,392-byte table block. -/
  tables : BitVec 64

/-- The structural indices Stage 1 produced for the input: every structural character, every
    unescaped quote (opening and closing) and the first byte of every scalar. -/
abbrev Call.indices (c : Call) : Array Nat := (stage1IndexGlobal c.input).indices

/-- Number of 64-byte blocks of the input, hence of bitmap words Stage 1 wrote. -/
abbrev Call.blockCount (c : Call) : Nat := (c.input.size + 63) / 64

/-- What the caller must guarantee about the arguments. -/
structure Call.WellFormed (c : Call) : Prop where
  /-- The input is shorter than 2 GiB (Stage 1's limit). -/
  size_lt_2GiB : c.input.size < 2 ^ 31
  /-- Stage 1 succeeded: the input is valid UTF-8 … -/
  utf8 : isValidUtf8 c.input = true
  /-- … and does not end inside a string. -/
  strings_closed : (stage1IndexGlobal c.input).unclosedString = false
  /-- 64 readable bytes follow the input. -/
  padding_length : c.padding.length = 64
  /-- The input with its padding ends at least 64 bytes before the end of the address space.
      The kernel compares positions in it as unsigned numbers; and when it finds no further
      backslash in the input's bitmap words it may take a "position" from the word after the
      last block's, whose contents are arbitrary: up to 126 bytes past the input's end. That
      value is only compared against (as `buf + position`), never dereferenced, but the
      addition must not wrap. -/
  input_no_wrap : c.buf.toNat + c.input.size + 128 < 2 ^ 64
  /-- Nor does the index array with its 8 extra entries. -/
  idx_no_wrap : c.idx.toNat + 4 * (c.indices.size + 8) < 2 ^ 64
  /-- Two tape words per index, plus the two root words. -/
  tape_has_room : 2 * c.indices.size + 2 ≤ c.tapeCap

/-- Capacity of the string buffer in bytes: every string costs its length plus five bytes, and
    copies run up to 32 bytes past a string's end. -/
abbrev Call.strbufCap (c : Call) : Nat := 3 * c.input.size + 64

/-- Bytes of stack the function uses below the entry stack pointer: its own 432-byte frame plus
    2,048 bytes for the exact decimal-to-double fallback. -/
abbrev stackBytes : Nat := 2480

/-- The machine code of the function, loaded at address `base` (the 2,540 instruction words
    extracted from the assembled `asm/stage2.S`). -/
abbrev machineCode (base : BitVec 64) : Program := stage2WordsProgram base

/-- The machine is about to execute the first instruction of the function, with the arguments
    of `c` passed per the AArch64 C calling convention and a 16-byte-aligned stack pointer. -/
structure AtEntry (base : BitVec 64) (c : Call) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  sp_aligned : s.sp &&& 0xf#64 = 0#64
  arg_buf : s.readReg64 .x0 = c.buf
  arg_len : s.readReg64 .x1 = BitVec.ofNat 64 c.input.size
  arg_idx : s.readReg64 .x2 = c.idx
  arg_n : s.readReg64 .x3 = BitVec.ofNat 64 c.indices.size
  arg_tape : s.readReg64 .x4 = c.tape
  arg_strbuf : s.readReg64 .x5 = c.strbuf
  arg_ext : s.readReg64 .x6 = c.ext
  arg_tables : s.readReg64 .x7 = c.tables

/-- Where the function returns to: the link register at entry. -/
abbrev returnAddress (entry : State) : BitVec 64 := entry.readReg64 .x30

/-! ## Memory -/

/-- Little-endian byte image of the `n` 64-bit words `f 0, …, f (n - 1)`. -/
def u64Bytes (n : Nat) (f : Nat → BitVec 64) : List (BitVec 8) :=
  (List.range (8 * n)).map (fun i => (f (i / 8)).extractLsb' (8 * (i % 8)) 8)

/-- The memory the function only reads (`↦ᵣ` grants no write permission):
    * the input followed by its 64 bytes of padding;
    * the `ext` block: the bitmap address and `bs_start` (`firstBsBlockOffset`);
    * the backslash bitmap, one reference word (`bsBitmapWord`) per block, and one more word;
    * the table block. -/
def ReadOnlyMemory (c : Call) : SepProp :=
  (c.buf ↦ᵣ (inputBytes c.input ++ c.padding)) ∗
  (c.ext ↦ᵣ u64Bytes 2 (fun i => if i = 0 then c.bitmap else firstBsBlockOffset c.input)) ∗
  (c.bitmap ↦ᵣ u64Bytes (c.blockCount + 1)
    (fun b => if b < c.blockCount then bsBitmapWord c.input b else c.bitmapPad)) ∗
  (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec)

/-- The index array holds Stage 1's indices as `uint32_t`s in its first `n` entries. -/
def HoldsIndices (idxData : Nat → BitVec 32) (indices : Array Nat) : Prop :=
  ∀ j (hj : j < indices.size), idxData j = BitVec.ofNat 32 indices[j]

/-- The memory the function may write, with its current contents: the index array (`n` entries
    and 8 more, which the function overwrites with sentinels), the tape, the string buffer, and
    `stackBytes` bytes of stack below the entry stack pointer `sp`. -/
def WritableMemory (c : Call) (sp : BitVec 64) (idxData : Nat → BitVec 32)
    (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8)) : SepProp :=
  u32Buf c.idx (c.indices.size + 8) idxData ∗
  u64Buf c.tape c.tapeCap tapeData ∗
  (c.strbuf ↦ₛ strData) ∗
  ((sp - BitVec.ofNat 64 stackBytes) ↦ₛ stackData)

/-! ## The result -/

/-- The output as the reading rule `decodeTape` wants it: the first `k` tape words and the whole
    string buffer. -/
def tapeImage (tapeData : Nat → BitVec 64) (strData : List (BitVec 8)) (k : Nat) : TapeImage where
  words := (Array.range k).map (fun i => UInt64.ofBitVec (tapeData i))
  strbuf := ⟨(strData.map UInt8.ofBitVec).toArray⟩

/-- The function's return value: `x0` read as a signed 64-bit integer (`int64_t`). -/
abbrev returnValue (final : State) : Int := (final.readReg64 .x0).toInt

/-- The registers a C callee must hand back as it found them: `sp`, the platform register
    `x18`, `x19..x30`, and `v8..v15` (which the function never writes). -/
structure RegistersRestored (entry final : State) : Prop where
  sp : final.sp = entry.sp
  x18 : final.readReg64 .x18 = entry.readReg64 .x18
  gprs : ∀ r ∈ [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30],
    final.readReg64 r = entry.readReg64 r
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → final.readVReg128 i = entry.readVReg128 i

/-! ## The statement -/

/-- **Correctness of `_simdjson_stage2`** (to be proved).

    Let the function's machine code be loaded at any address `base`, and let the machine be at
    its entry (`AtEntry`) for a well-formed call `c`, owning the read-only memory
    (`ReadOnlyMemory`: input and padding, `ext` block, bitmap, tables) and the writable memory
    (`WritableMemory`: index array holding Stage 1's indices, tape, string buffer and stack, the
    last three with arbitrary contents).

    Then execution reaches the return address in a state `final`, having touched no other
    memory and written none of the read-only memory, where

    * the return value and the output satisfy `Stage2Correct`: if the input is a JSON text
      whose value `simdjson::dom` can represent (`(parseJson input).bind toDom = some v`), the
      function returns the number of tape words and those words, with the string buffer, decode
      to `v`; otherwise it returns `-1`;
    * the index array still starts with Stage 1's indices;
    * `sp`, `x18`, the callee-saved registers and `v8..v15` are restored. -/
def Stage2CorrectStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State)
    (idxData : Nat → BitVec 32) (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8)),
    c.WellFormed → AtEntry base c entry →
    HoldsIndices idxData c.indices →
    strData.length = c.strbufCap → stackData.length = stackBytes →
    SepWP (machineCode base) (returnAddress entry) entry
      (ReadOnlyMemory c ∗ WritableMemory c entry.sp idxData tapeData strData stackData)
      (fun final memory =>
        ∃ (idxData' : Nat → BitVec 32) (tapeData' : Nat → BitVec 64)
          (strData' stackData' : List (BitVec 8)),
          (memory ⊢ ReadOnlyMemory c ∗
            WritableMemory c entry.sp idxData' tapeData' strData' stackData') ∧
          strData'.length = c.strbufCap ∧ stackData'.length = stackBytes ∧
          Stage2Correct c.input (returnValue final) (tapeImage tapeData' strData') ∧
          HoldsIndices idxData' c.indices ∧
          RegistersRestored entry final)

end SimdJson.Stage2
