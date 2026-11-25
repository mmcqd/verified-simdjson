import SimdJson.Proofs.Stage1Mid
import SimdJson.Proofs.Stage1Bridge

/-!
# Statements of the Two Per-Iteration Theorems, and the Final Postcondition

`FullIterSpec` / `TailIterSpec` are the *statements* (as `Prop`s) of "one full-block iteration"
and "the space-padded tail iteration" of `_simdjson_stage1_lut`. They are proved in
`IterAsm.lean`; the whole-function proof in `Stage1Main.lean` is developed against these
statements as hypotheses, so the two files can be written independently.

The mode an iteration ends in (`nextModeAt`) is a function of the machine state at its start
(streak counter `x19`, UTF-8 carry `x24`, threshold), because Modes 1 and 2 return to Mode 0
adaptively; the whole-function proof therefore quantifies over the mode at every loop head.

`FinalPost` is the postcondition of the whole function.
-/

namespace SimdJson.Proofs.IterDefs

open Arm64 ProofLib SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.Stage1Mid
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt CalleeSaved calleeSavedPreserved frameSlots)

/-- The mode in which the iteration over block `n` ends, read off the state `s` at its start
    (loop head or tail check of mode `m`, threshold `thresh`). -/
def nextModeAt (m : Mode) (input : ByteArray) (n : Nat) (thresh : BitVec 64) (s : State) : Mode :=
  iterNext m (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
    (s.readReg64 .x19) thresh (s.readReg64 .x24)

/-- One full 64-byte block: from the loop head of mode `m` with `n` blocks done and at least
    one more full block in the input, to the loop head (if another full block follows, i.e.
    `x0 <u x1`) or the tail check of the next mode, with the invariant at `n + 1`. -/
def FullIterSpec : Prop :=
  ∀ (m : Mode) (base lut out bmap extra spv x18v buf thresh stay : BitVec 64) (s : State)
    (F : SepProp) (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32)
    (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64),
    s.pc = loopHeadPC base m → s.status = .Running →
    s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n) →
    64 * (n + 1) ≤ input.size →
    LoopState m input lut out bmap spv x18v thresh n arr bm r s →
    spv &&& 0xf#64 = 0#64 → input.size + 8 ≤ cap → numBlocks input ≤ bcap →
    input.size < 2 ^ 31 →
    SepWP (stage1WordsProgram base)
      (if (buf + BitVec.ofNat 64 (64 * (n + 1))).ult (s.readReg64 .x1)
        then loopHeadPC base (nextModeAt m input n thresh s)
        else tailCheckPC base (nextModeAt m input n thresh s)) s
      (bytesAt buf (inputBytes input) ∗
        LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (fun sf Pf => ∃ (arr' : Nat → BitVec 32) (bm' : Nat → BitVec 64) (r' : Fin 4 → BitVec 64)
          (thresh' stay' : BitVec 64),
        (Pf ⊢ bytesAt buf (inputBytes input) ∗
          LoopMem input lut out bmap extra spv cap bcap (n + 1) arr' bm' r' thresh' stay' ∗ F) ∧
        LoopState (nextModeAt m input n thresh s) input lut out bmap spv x18v thresh' (n + 1)
          arr' bm' r' sf ∧
        sf.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (n + 1)) ∧
        sf.readReg64 .x1 = s.readReg64 .x1)

/-- The tail block: from the tail check of mode `m` with all `n = size / 64` full blocks done
    and `rem = size % 64 ≠ 0` bytes left (the `tail_rem` cell at `spv + 288` holds `rem`), copy
    the tail into the space-padded scratch block, process it, and arrive at the tail check of
    the next mode with the invariant at `n + 1` and the `tail_rem` cell zeroed. -/
def TailIterSpec : Prop :=
  ∀ (m : Mode) (base lut out bmap extra spv x18v buf thresh stay : BitVec 64) (s : State)
    (F : SepProp) (input : ByteArray) (n cap bcap rem : Nat) (arr : Nat → BitVec 32)
    (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (scratch : List (BitVec 8)),
    s.pc = tailCheckPC base m → s.status = .Running →
    s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n) →
    rem = input.size - 64 * n → 64 * n ≤ input.size → 1 ≤ rem → rem ≤ 63 →
    LoopState m input lut out bmap spv x18v thresh n arr bm r s →
    spv &&& 0xf#64 = 0#64 → scratch.length = 64 → input.size + 8 ≤ cap →
    numBlocks input ≤ bcap → input.size < 2 ^ 31 →
    SepWP (stage1WordsProgram base) (tailCheckPC base (nextModeAt m input n thresh s)) s
      (bytesAt buf (inputBytes input) ∗ bytesAt (spv + 64#64) scratch ∗
        ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem) ∗
        LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (fun sf Pf => ∃ (arr' : Nat → BitVec 32) (bm' : Nat → BitVec 64) (r' : Fin 4 → BitVec 64)
          (thresh' stay' : BitVec 64) (scratch' : List (BitVec 8)),
        scratch'.length = 64 ∧
        (Pf ⊢ bytesAt buf (inputBytes input) ∗ bytesAt (spv + 64#64) scratch' ∗
          ((spv + 288#64) ↦₆₄ 0#64) ∗
          LoopMem input lut out bmap extra spv cap bcap (n + 1) arr' bm' r' thresh' stay' ∗ F) ∧
        LoopState (nextModeAt m input n thresh s) input lut out bmap spv x18v thresh' (n + 1)
          arr' bm' r' sf)

/-- Postcondition of the whole function at the return address. `spi` is the stack pointer at
    entry (restored on return), `x18v` the entry value of `x18`, `c` the entry values of the
    callee-saved registers.

    * the output array starts with the reference structural indices;
    * the first `numBlocks input` words of the backslash bitmap are the reference bitmap words;
    * `extra[1]` (`bs_start`) is the offset of the first 64-byte block containing a backslash
      (`-1` if none), while `extra[0]` still points at the bitmap;
    * the stack cells the function owns (ring, scratch block, `tail_rem` cell, five scratch
      slots, callee-saved slots; all below `spi`) are returned with unspecified contents except
      the callee-saved slots. -/
def FinalPost (input : ByteArray) (buf lut out bmap extra spi x18v : BitVec 64) (cap bcap : Nat)
    (c : CalleeSaved) : State → SepProp → Prop :=
  fun sf Pf => ∃ (arr' : Nat → BitVec 32) (bm' : Nat → BitVec 64) (r' : Fin 4 → BitVec 64)
      (scratch' : List (BitVec 8)) (rem' s32 s40 s48 s56 s296 : BitVec 64),
    scratch'.length = 64 ∧
    (Pf ⊢ bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
      u64Buf bmap bcap bm' ∗ extraMem extra bmap (firstBsBlockOffset input) ∗
      ringMem (spi - 304#64) r' ∗ bytesAt (spi - 304#64 + 64#64) scratch' ∗
      ((spi - 304#64 + 288#64) ↦₆₄ rem') ∗ s1xStack (spi - 304#64) s32 s40 s48 s56 s296 ∗
      frameSlots (spi - 304#64) c) ∧
    sf.readReg64 .x0 = stage1Ret input ∧
    (∀ j (hj : j < (stage1IndexGlobal input).indices.size),
      arr' j = BitVec.ofNat 32 ((stage1IndexGlobal input).indices[j])) ∧
    (∀ b, b < numBlocks input → bm' b = bsBitmapWord input b) ∧
    sf.sp = spi ∧ sf.readReg64 .x18 = x18v ∧ calleeSavedPreserved c sf

end SimdJson.Proofs.IterDefs
