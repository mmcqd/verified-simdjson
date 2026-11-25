import SimdJson.Proofs.IterAsm
import SimdJson.Proofs.Stage1Main

/-!
# Correctness of `_simdjson_stage1_lut` (3-mode, ring-buffered Stage 1 kernel)

The top-level statement, in two forms:

* `SimdJson.Stage1.stage1_correct` — the readable one. Its vocabulary (`Call`, `Call.WellFormed`,
  `AtEntry`, `CallerMemory`, `StackFrame`, `ValidUtf8`, `EndsInsideString`, `HoldsIndices`,
  `HoldsBackslashBitmap`, `RegistersRestored`) is defined in this file and is meant to be read
  top to bottom.
* `SimdJson.Stage1.stage1_correct_flat` — the same fact with every hypothesis spelled out
  (`Stage1Main.stage1_correct_of_iters` instantiated with the two per-iteration theorems of
  `IterAsm`). The readable theorem is derived from it.

```c
// C prototype of the verified function (see include/verified_simdjson.h)
//   extra[0] (in):  pointer to a uint64_t-per-64-byte-block bitmap; receives every block's
//                   backslash mask
//   extra[1] (out): byte offset of the first block containing a backslash (UINT64_MAX if none)
int64_t simdjson_stage1_lut(const uint8_t *buf, size_t len, uint32_t *out, const void *lut,
                            uint64_t *extra);
```
-/

namespace SimdJson.Stage1

open Arm64 ProofLib SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.Stage1Loop (stage1Ret u64Buf extraMem s1xStack)
open SimdJson.Proofs.IterDefs
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt CalleeSaved calleeSavedPreserved frameSlots)

/-! ## The call -/

/-- One call `simdjson_stage1_lut(buf, len, out, lut, extra)`: the JSON text and where things
    live. -/
structure Call where
  /-- The JSON text; `len = input.size`. -/
  input : ByteArray
  /-- Address of the first input byte. -/
  buf : BitVec 64
  /-- Address of the `uint32_t` output array. -/
  out : BitVec 64
  /-- Capacity of the output array, in `uint32_t` entries. -/
  outCap : Nat
  /-- Address of the 24,576-byte lookup table (filled by `stage1_lut.c`). -/
  lut : BitVec 64
  /-- Address of the two-word `extra` block: `extra[0]` holds the bitmap address on entry,
      `extra[1]` receives the offset of the first block containing a backslash. -/
  extra : BitVec 64
  /-- Address of the backslash bitmap (one `uint64_t` per 64-byte block of input). -/
  bitmap : BitVec 64
  /-- Capacity of the backslash bitmap, in `uint64_t` words. -/
  bitmapCap : Nat

/-- Number of 64-byte blocks the function processes: `⌈len / 64⌉` (the last one padded with
    spaces). -/
abbrev blockCount (input : ByteArray) : Nat := (input.size + 63) / 64

/-- What the caller must guarantee about the arguments. -/
structure Call.WellFormed (c : Call) : Prop where
  /-- The input is shorter than 2 GiB (block offsets are kept in sign-extended 32-bit
      registers). -/
  size_lt_2GiB : c.input.size < 2 ^ 31
  /-- The input does not wrap around the end of the address space. -/
  input_no_wrap : c.buf.toNat + c.input.size < 2 ^ 64
  /-- Room for one index per input byte plus 8 entries of slack (the kernel stores whole
      vectors, so it may write up to 8 entries past the last real index). -/
  out_has_slack : c.input.size + 8 ≤ c.outCap
  /-- One bitmap word per block. -/
  bitmap_has_room : blockCount c.input ≤ c.bitmapCap

/-- The machine code of the function, loaded at address `base` (the 1230 instruction words
    extracted from the assembled `asm/stage1.S`). -/
abbrev machineCode (base : BitVec 64) : Program := stage1WordsProgram base

/-- The machine is about to execute the first instruction of the function, with the arguments
    of `c` passed per the AArch64 C calling convention and a 16-byte-aligned stack pointer. -/
structure AtEntry (base : BitVec 64) (c : Call) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  sp_aligned : s.sp &&& 0xf#64 = 0#64
  arg_buf : s.readReg64 .x0 = c.buf
  arg_len : s.readReg64 .x1 = BitVec.ofNat 64 c.input.size
  arg_out : s.readReg64 .x2 = c.out
  arg_lut : s.readReg64 .x3 = c.lut
  arg_extra : s.readReg64 .x4 = c.extra

/-- Where the function returns to: the link register at entry. -/
abbrev returnAddress (entry : State) : BitVec 64 := entry.readReg64 .x30

/-! ## Memory -/

/-- The caller's memory the function is given: the input bytes at `buf` (read-only use), the
    lookup table at `lut` (read-only), the output array at `out` (currently holding `outData`),
    the backslash bitmap (currently holding `bitmapData`), and the `extra` block, whose first
    word is the bitmap address and whose second word currently holds `bsStart`. -/
def CallerMemory (c : Call) (outData : Nat → BitVec 32) (bitmapData : Nat → BitVec 64)
    (bsStart : BitVec 64) : SepProp :=
  bytesAt c.buf (inputBytes c.input) ∗ stage1LutMem c.lut ∗ u32Buf c.out c.outCap outData ∗
    u64Buf c.bitmap c.bitmapCap bitmapData ∗ extraMem c.extra c.bitmap bsStart

/-- Contents of the parts of the function's 304-byte stack frame that it actually touches. -/
structure Frame where
  /-- The 4-slot ring that delays index extraction by four blocks. -/
  ring : Fin 4 → BitVec 64
  /-- Saved bitmap address, `extra` address, streak threshold, start of the current stay in
      Mode 0, and saved `out` (five 8-byte slots). -/
  slot32 : BitVec 64
  slot40 : BitVec 64
  slot48 : BitVec 64
  slot56 : BitVec 64
  slot296 : BitVec 64
  /-- The 64-byte block the final partial block is copied into (padded with spaces). -/
  scratch : List (BitVec 8)
  scratch_length : scratch.length = 64
  /-- The saved `len % 64`. -/
  tailRem : BitVec 64
  /-- The save slots for `x19..x30` and `d8..d15`. -/
  saved : CalleeSaved

/-- Ownership of the stack frame below the entry stack pointer `sp`, holding `f`:

    | bytes below `sp` | contents                                   |
    |------------------|--------------------------------------------|
    | `304 .. 272`     | ring                                       |
    | `272 .. 240`     | bitmap, `extra`, threshold, stay start     |
    | `240 .. 176`     | scratch block                              |
    | `176 .. 16`      | callee-saved slots                         |
    | `16 .. 8`        | `tailRem`                                  |
    | `8 .. 0`         | saved `out`                                |
-/
def StackFrame (sp : BitVec 64) (f : Frame) : SepProp :=
  ringMem (sp - 304#64) f.ring ∗
    s1xStack (sp - 304#64) f.slot32 f.slot40 f.slot48 f.slot56 f.slot296 ∗
    bytesAt (sp - 304#64 + 64#64) f.scratch ∗
    ((sp - 304#64 + 288#64) ↦₆₄ f.tailRem) ∗ frameSlots (sp - 304#64) f.saved

/-! ## The result -/

/-- The structural indices of `input` according to the byte-at-a-time reference scanner
    `SimdJson.Spec.stage1IndexGlobal`: every structural character, every unescaped quote
    (opening and closing), and the first byte of every scalar. -/
abbrev referenceIndices (input : ByteArray) : Array Nat := (stage1IndexGlobal input).indices

/-- The output array starts with exactly the given indices, as `uint32_t`s, in order. -/
def HoldsIndices (outData : Nat → BitVec 32) (indices : Array Nat) : Prop :=
  ∀ j (hj : j < indices.size), outData j = BitVec.ofNat 32 indices[j]

/-- The bitmap holds, for every block `b` of the input, the reference backslash mask
    `SimdJson.Spec.bsBitmapWord input b`: bit `j` is set iff `input[64 b + j]` is `'\\'`. -/
def HoldsBackslashBitmap (bitmapData : Nat → BitVec 64) (input : ByteArray) : Prop :=
  ∀ b, b < blockCount input → bitmapData b = bsBitmapWord input b

/-- The input is well-formed UTF-8 per RFC 3629 (no overlong encodings, no surrogates, nothing
    above U+10FFFF, no truncated sequence), as decided by the reference validator
    `SimdJson.Spec.isValidUtf8`. -/
abbrev ValidUtf8 (input : ByteArray) : Prop := isValidUtf8 input = true

/-- The input ends inside a string literal: scanning it with the reference scanner, the last
    opening `"` is never closed. -/
abbrev EndsInsideString (input : ByteArray) : Prop :=
  (stage1IndexGlobal input).unclosedString = true

/-- The function's return value: `x0` read as a signed 64-bit integer (`int64_t`). -/
abbrev returnValue (final : State) : Int := (final.readReg64 .x0).toInt

theorem referenceIndices_size_le (input : ByteArray) :
    (referenceIndices input).size ≤ input.size := by
  have h := SimdJson.Proofs.Stage1Final.stage1Blocks_final input
  have hle := SimdJson.Proofs.Stage1Final.stage1Blocks_length_le input
    (SimdJson.Proofs.Stage1Compose.numBlocks input) (Nat.le_refl _)
  rw [h.1, Array.length_toList] at hle
  exact hle

/-- The bit pattern `stage1Ret` proved for `x0` is, read as an `int64_t`: `-2` if the input is
    not valid UTF-8, else `-1` if it ends inside a string, else the number of structural
    indices. -/
theorem toInt_stage1Ret (input : ByteArray) (hsize : input.size < 2 ^ 32) :
    (stage1Ret input).toInt =
      (if ¬ ValidUtf8 input then -2
       else if EndsInsideString input then -1
       else ((referenceIndices input).size : Int)) := by
  have hle := referenceIndices_size_le input
  unfold stage1Ret ValidUtf8 EndsInsideString
  by_cases hv : isValidUtf8 input = true
  · by_cases hu : (stage1IndexGlobal input).unclosedString = true
    · simp only [hv, hu, not_true_eq_false, ↓reduceIte, Bool.true_eq_false]
      decide
    · have hu' : (stage1IndexGlobal input).unclosedString = false := by simpa using hu
      simp only [hv, hu', not_true_eq_false, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hle' : (stage1IndexGlobal input).indices.size ≤ input.size := hle
      have hmod : (stage1IndexGlobal input).indices.size % 2 ^ 64 =
          (stage1IndexGlobal input).indices.size := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      split
      · rfl
      · omega
  · have hv' : isValidUtf8 input = false := by simpa using hv
    simp only [hv', ↓reduceIte, Bool.false_eq_true, not_false_eq_true]
    decide

/-- The registers a C callee must hand back as it found them: `sp`, the platform register
    `x18`, `x19..x30`, and the low 64 bits of `v8..v15`. -/
structure RegistersRestored (entry final : State) : Prop where
  sp : final.sp = entry.sp
  x18 : final.readReg64 .x18 = entry.readReg64 .x18
  calleeSaved : calleeSavedPreserved (CalleeSaved.ofState entry) final

/-! ## The theorem -/

/-- The same statement as `stage1_correct` below with every hypothesis spelled out. -/
theorem stage1_correct_flat (base : BitVec 64) (s : State) (input : ByteArray)
    (spi buf out lut extra bmap bsOld remOld s32 s40 s48 s56 s296 : BitVec 64) (cap bcap : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (scratch : List (BitVec 8)) (rOld : Fin 4 → BitVec 64) (old : CalleeSaved)
    (hpc : s.pc = base) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 input.size)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut)
    (hx4 : s.readReg64 .x4 = extra)
    (hsize : input.size < 2 ^ 31) (hwrap : buf.toNat + input.size < 2 ^ 64)
    (hcap : input.size + 8 ≤ cap) (hbcap : (input.size + 63) / 64 ≤ bcap)
    (hscr : scratch.length = 64) :
    SepWP (stage1WordsProgram base) (s.readReg64 .x30) s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        u64Buf bmap bcap bm ∗ extraMem extra bmap bsOld ∗
        ringMem (spi - 304#64) rOld ∗ bytesAt (spi - 304#64 + 64#64) scratch ∗
        ((spi - 304#64 + 288#64) ↦₆₄ remOld) ∗ s1xStack (spi - 304#64) s32 s40 s48 s56 s296 ∗
        frameSlots (spi - 304#64) old)
      (FinalPost input buf lut out bmap extra spi (s.readReg64 .x18) cap bcap
        (CalleeSaved.ofState s)) :=
  SimdJson.Proofs.Stage1Main.stage1_correct_of_iters
    SimdJson.Proofs.IterAsm.full_iter_spec SimdJson.Proofs.IterAsm.tail_iter_spec
    base s input spi buf out lut extra bmap bsOld remOld s32 s40 s48 s56 s296 cap bcap arr bm
    scratch rOld old hpc hrun hsp halign hx0 hx1 hx2 hx3 hx4 hsize hwrap hcap hbcap hscr

/-- **Correctness of `_simdjson_stage1_lut`.**

    Let the function's machine code be loaded at any address `base`, and let the machine be at
    its entry (`AtEntry`) for a well-formed call `c`, owning the caller's memory
    (`CallerMemory`: input, lookup table, output array, backslash bitmap and `extra` block, the
    last three with arbitrary contents) and a stack frame below `sp` (`StackFrame`, arbitrary
    contents `frame`).

    Then execution reaches the return address in a state `final`, having touched no other
    memory, where

    * the input and the lookup table are unchanged, `extra[0]` still points at the bitmap, and
      the stack frame is handed back;
    * the return value is `-2` if the input is not valid UTF-8, otherwise `-1` if it ends inside
      a string, otherwise the number of structural indices;
    * the output array starts with exactly the indices of the reference scanner (whatever the
      return value);
    * the bitmap holds the reference backslash mask of every block, and `extra[1]` is the
      offset of the first block containing a backslash (`-1` if there is none);
    * `sp`, `x18` and the callee-saved registers are restored. -/
theorem stage1_correct (base : BitVec 64) (c : Call) (entry : State)
    (outData : Nat → BitVec 32) (bitmapData : Nat → BitVec 64) (bsStart : BitVec 64)
    (frame : Frame)
    (hcall : c.WellFormed) (hentry : AtEntry base c entry) :
    SepWP (machineCode base) (returnAddress entry) entry
      (CallerMemory c outData bitmapData bsStart ∗ StackFrame entry.sp frame)
      (fun final memory => ∃ (outData' : Nat → BitVec 32) (bitmapData' : Nat → BitVec 64)
          (frame' : Frame),
        (memory ⊢ CallerMemory c outData' bitmapData' (firstBsBlockOffset c.input) ∗
          StackFrame entry.sp frame') ∧
        returnValue final =
          (if ¬ ValidUtf8 c.input then -2
           else if EndsInsideString c.input then -1
           else ((referenceIndices c.input).size : Int)) ∧
        HoldsIndices outData' (referenceIndices c.input) ∧
        HoldsBackslashBitmap bitmapData' c.input ∧
        RegistersRestored entry final) := by
  have h := stage1_correct_flat base entry c.input entry.sp c.buf c.out c.lut c.extra c.bitmap
    bsStart frame.tailRem frame.slot32 frame.slot40 frame.slot48 frame.slot56 frame.slot296
    c.outCap c.bitmapCap outData bitmapData frame.scratch frame.ring frame.saved
    hentry.pc hentry.running rfl hentry.sp_aligned hentry.arg_buf hentry.arg_len hentry.arg_out
    hentry.arg_lut hentry.arg_extra hcall.size_lt_2GiB hcall.input_no_wrap hcall.out_has_slack
    hcall.bitmap_has_room frame.scratch_length
  refine SepWP.weaken_pre (Entails.of_eq (by unfold CallerMemory StackFrame; ac_rfl))
    (SepWP.mono h ?_)
  rintro final memory _ _
    ⟨outData', bm', r', scratch', rem', s32, s40, s48, s56, s296, hscr', hent, hx0, hidx, hbm,
      hsp, hx18, hcs⟩
  refine ⟨outData', bm',
    ⟨r', s32, s40, s48, s56, s296, scratch', hscr', rem', CalleeSaved.ofState entry⟩,
    Entails.trans hent (Entails.of_eq (by unfold CallerMemory StackFrame; ac_rfl)),
    ?_, hidx, hbm, ⟨hsp, hx18, hcs⟩⟩
  show (final.readReg64 .x0).toInt = _
  rw [hx0]
  exact toInt_stage1Ret c.input (by have := hcall.size_lt_2GiB; omega)

end SimdJson.Stage1
