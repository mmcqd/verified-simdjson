import SimdJson.Proofs.Stage1Correct
import SimdJson.Proofs.Stage2Statement

/-!
# The two kernels together: the statement

`stage1_correct` (`Stage1Correct.lean`) and `Stage2CorrectStatement` (`Stage2Statement.lean`) are
about two separate functions; the code that calls one and then the other is C and is not
verified. This file states that the two theorems fit: **what Stage 1 guarantees on return is
what Stage 2 requires on entry**, so that a caller who

1. calls `simdjson_stage1_lut(buf, len, out, lut, extra)`,
2. stops if it returns a negative number, and otherwise
3. calls `simdjson_stage2(buf, len, out, n, tape, strbuf, extra, tables)` with the returned `n`,

gets the specification's answer:

* if Stage 1 returns a negative number, the input is not a JSON text (`-2`: not UTF-8, by the
  definition of `parseJson`; `-1`: it ends inside a string, `Stage1RejectsStatement`);
* otherwise Stage 2 returns the number of tape words and the tape decodes to
  `(parseJson input).bind toDom`, or `-1` if that is `none` (`PipelineStatement`).

`PipelineStatement` is `Stage2CorrectStatement` with its precondition replaced by what the
caller actually holds after step 1: Stage 1's memory exactly as `stage1_correct` hands it back,
plus the memory only Stage 2 needs. Proving it is bookkeeping (splitting the index array and
the bitmap at the sizes Stage 2 wants, viewing the input and the bitmap as read-only); the point
of stating it is that the two contracts were written at different times and nothing else checks
that the sizes, the padding, the bitmap's extra word and the `extra` block line up.

What the caller must provide beyond Stage 1's own preconditions, all visible below: 64 readable
bytes after the input, one bitmap word more than Stage 1 needs, the tape, the string buffer, the
tables, and 2,480 bytes of stack.
-/

namespace SimdJson.Pipeline

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Bridge (inputBytes)
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)

/-- **Stage 1 rejects only what is not JSON** (to be proved; pure): a text that ends inside a
    string, as the reference scanner sees it, is not a JSON text. (A text that is not valid
    UTF-8 is not one by the definition of `parseJson`.) -/
def Stage1RejectsStatement : Prop :=
  ∀ input : ByteArray, (stage1IndexGlobal input).unclosedString = true → parseJson input = none

/-- What the caller supplies for Stage 2 beyond Stage 1's arguments. -/
structure Extra where
  /-- The 64 bytes after the input (any contents). -/
  padding : List (BitVec 8)
  /-- Address and capacity (in words) of the tape. -/
  tape : BitVec 64
  tapeCap : Nat
  /-- Address of the string buffer. -/
  strbuf : BitVec 64
  /-- Address of the 13,392-byte table block. -/
  tables : BitVec 64

/-- The Stage 2 call that follows the Stage 1 call `c`: same input, Stage 1's output array as
    the index array, Stage 1's `extra` block and bitmap. `bitmapPad` is whatever the bitmap word
    after the last block's holds. -/
def stage2Call (c : Stage1.Call) (x : Extra) (bitmapPad : BitVec 64) : Stage2.Call where
  input := c.input
  padding := x.padding
  buf := c.buf
  idx := c.out
  tape := x.tape
  tapeCap := x.tapeCap
  strbuf := x.strbuf
  ext := c.extra
  bitmap := c.bitmap
  bitmapPad := bitmapPad
  tables := x.tables

/-- Number of indices Stage 1 returned. -/
abbrev indexCount (c : Stage1.Call) : Nat := (Stage1.referenceIndices c.input).size

/-- What the caller owns when it calls Stage 2: Stage 1's memory as `stage1_correct` returns it
    (input, lookup table, output array, bitmap, `extra` block with `bs_start` filled in), the
    padding after the input, the tables, the tape, the string buffer and the stack. -/
def CallerMemory (c : Stage1.Call) (x : Extra) (sp : BitVec 64)
    (outData : Nat → BitVec 32) (bitmapData tapeData : Nat → BitVec 64)
    (strData stackData : List (BitVec 8)) : SepProp :=
  Stage1.CallerMemory c outData bitmapData (firstBsBlockOffset c.input) ∗
  ((c.buf + BitVec.ofNat 64 c.input.size) ↦ₛ x.padding) ∗
  (x.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗
  u64Buf x.tape x.tapeCap tapeData ∗
  (x.strbuf ↦ₛ strData) ∗
  ((sp - BitVec.ofNat 64 Stage2.stackBytes) ↦ₛ stackData)

/-- The parts of Stage 1's memory Stage 2 has no use for: the lookup table, the output array
    beyond the indices and their 8 extra entries, the bitmap beyond one word past the last
    block's. -/
def Leftover (c : Stage1.Call) (outData : Nat → BitVec 32) (bitmapData : Nat → BitVec 64) :
    SepProp :=
  stage1LutMem c.lut ∗
  u32Buf (c.out + BitVec.ofNat 64 (4 * (indexCount c + 8))) (c.outCap - (indexCount c + 8))
    (fun i => outData (indexCount c + 8 + i)) ∗
  u64Buf (c.bitmap + BitVec.ofNat 64 (8 * (Stage1.blockCount c.input + 1)))
    (c.bitmapCap - (Stage1.blockCount c.input + 1))
    (fun i => bitmapData (Stage1.blockCount c.input + 1 + i))

/-- **The pipeline is correct** (to be proved from `Stage2CorrectStatement`).

    Let Stage 1 have returned `n ≥ 0` for the well-formed call `c` — so the input is valid UTF-8
    and does not end inside a string, the output array holds the reference indices and the
    bitmap the reference backslash masks — and let the caller own `CallerMemory`, with 64 bytes
    of padding after the input that end at least 64 bytes before the end of the address space, an index array that does not
    wrap, a tape of at least `2 n + 2` words, a bitmap of at least one word more than there are
    blocks, a string buffer of `3 len + 64` bytes and 2,480 bytes of stack.

    Then, entered with Stage 1's results as arguments, `_simdjson_stage2` returns having done
    what `Stage2Correct` says — the number of tape words and a tape that decodes to
    `(parseJson input).bind toDom`, or `-1` if that is `none` — and hands back the memory, the
    index array still starting with Stage 1's indices and the callee-saved registers restored. -/
def PipelineStatement : Prop :=
  ∀ (base : BitVec 64) (c : Stage1.Call) (x : Extra) (entry : State)
    (outData : Nat → BitVec 32) (bitmapData tapeData : Nat → BitVec 64)
    (strData stackData : List (BitVec 8)),
    c.WellFormed →
    -- what Stage 1 established (`stage1_correct` with a non-negative return value)
    isValidUtf8 c.input = true → (stage1IndexGlobal c.input).unclosedString = false →
    Stage1.HoldsIndices outData (Stage1.referenceIndices c.input) →
    Stage1.HoldsBackslashBitmap bitmapData c.input →
    -- what the caller adds
    x.padding.length = 64 →
    c.buf.toNat + c.input.size + 128 < 2 ^ 64 →
    c.out.toNat + 4 * (indexCount c + 8) < 2 ^ 64 →
    2 * indexCount c + 2 ≤ x.tapeCap →
    Stage1.blockCount c.input + 1 ≤ c.bitmapCap →
    strData.length = 3 * c.input.size + 64 → stackData.length = Stage2.stackBytes →
    let c2 := stage2Call c x (bitmapData (Stage1.blockCount c.input))
    Stage2.AtEntry base c2 entry →
    SepWP (Stage2.machineCode base) (Stage2.returnAddress entry) entry
      (CallerMemory c x entry.sp outData bitmapData tapeData strData stackData)
      (fun final memory =>
        ∃ (idxData' : Nat → BitVec 32) (tapeData' : Nat → BitVec 64)
          (strData' stackData' : List (BitVec 8)),
          (memory ⊢ Stage2.ReadOnlyMemory c2 ∗
            Stage2.WritableMemory c2 entry.sp idxData' tapeData' strData' stackData' ∗
            Leftover c outData bitmapData) ∧
          strData'.length = 3 * c.input.size + 64 ∧ stackData'.length = Stage2.stackBytes ∧
          Stage2Correct c.input (Stage2.returnValue final) (Stage2.tapeImage tapeData' strData') ∧
          Stage2.HoldsIndices idxData' (Stage1.referenceIndices c.input) ∧
          Stage2.RegistersRestored entry final)

end SimdJson.Pipeline
