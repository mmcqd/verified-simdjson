import SimdJson.Proofs.Stage1Final
import SimdJson.Proofs.FlattenAsm

/-!
# Mid-Iteration States and the Per-Iteration Postcondition

Shared vocabulary for composing one loop iteration of `_simdjson_stage1_lut` out of the block
theorems. Block `n` (bytes `blockBytes input n`) is being processed; `CoreState … n …` (the
mode-independent part of `LoopState`) still describes the state *before* the block.

* `LoopMem …`: the memory every iteration owns besides the input bytes — ring, LUT, output
  array, backslash bitmap, the `extra` struct (`bs_start`) and the five extra stack slots.
* `donePC base m' s`: where an iteration that ends in mode `m'` goes — the loop head of `m'` if
  `x0 <u x1`, else its tail check.
* `utf8MidNext`, `bsMidNext`, `iterNext`: the mode an iteration ends in. Modes are no longer
  sticky: Mode 2 and Mode 1 return to Mode 0 after a streak (`x19`) of blocks that did not need
  them reaches the adaptive threshold (`[sp + 48]`), so the next mode is a function of the
  *machine state* at the start of the iteration, not of the input alone.
* `IterPost m' …`: postcondition of every iteration chain — `LoopState m' … (n + 1) …`, `x0`/`x1`
  unchanged, and `LoopMem` at `n + 1`.
* `NobsMid`, `Utf8Entry`, `Utf8Mid`, `BsMid`: the state at `.Lnobs_2mask`,
  `.Lutf8_nobs_do_utf8`, `base + 0x744` (Mode 2 two-mask Stage 1A) and `.Lbs_3mask`.
-/

namespace SimdJson.Proofs.Stage1Mid

open Arm64 ProofLib SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)

/-! ## Memory -/

/-- Everything the loop owns besides the input bytes: the 4-slot ring, the LUT, the output
    array (`arr`), the backslash bitmap (`bm`, `bcap` words), the `extra` struct whose
    `bs_start` field holds `firstBsUpTo input nb`, and the stack slots `[sp + 32..63]`,
    `[sp + 296]` (`thresh` = adaptive streak threshold, `stay` = start of the current stay in
    Mode 0). -/
def LoopMem (input : ByteArray) (lut out bmap extra spv : BitVec 64) (cap bcap nb : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (thresh stay : BitVec 64) : SepProp :=
  ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ u64Buf bmap bcap bm ∗
    extraMem extra bmap (firstBsUpTo input nb) ∗ s1xStack spv bmap extra thresh stay out

/-! ## Where an iteration goes -/

/-- Exit PC of an iteration that ends in mode `m'`, from entry state `s` (`x0`, `x1` are not
    written by any block after the load). -/
def donePC (base : BitVec 64) (m' : Mode) (s : State) : BitVec 64 :=
  if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base m' else tailCheckPC base m'

/-- Mode after a Mode 2 block without backslash, given the streak counter `x19` *after* the
    block (`csinc x19, xzr, x19, ne`): back to Mode 0 once the streak reaches `thresh`. -/
def utf8MidNext (x19 thresh : BitVec 64) : Mode :=
  if thresh.toNat ≤ x19.toNat then .nobs else .utf8

/-- Mode after a Mode 1 block, given the streak counter `x19` at `.Lbs_3mask` (i.e. after the
    UTF-8 step, which sets it to `-1` on its slow path): the 3-mask code resets it to `0` if the
    block has a backslash or ends escaped and increments it otherwise; Mode 1 returns to Mode 0
    once it reaches `thresh`. -/
def bsMidNext (bytes : Fin 64 → UInt8) (escAfter : Bool) (x19 thresh : BitVec 64) : Mode :=
  if hasBackslash bytes = true ∨ escAfter = true then .bs
  else if thresh.toNat ≤ (x19 + 1#64).toNat then .nobs else .bs

/-- `x19` at `.Lbs_3mask` when the block was loaded in Mode 1 with streak `x19` and carry
    `x24`: `-1` if the UTF-8 slow path ran (non-ASCII block or pending carry), else unchanged. -/
def bsMidX19 (bytes : Fin 64 → UInt8) (x19 x24 : BitVec 64) : BitVec 64 :=
  if hasNonAscii bytes = true ∨ x24 &&& 0x8888888888888888#64 ≠ 0#64 then -1#64 else x19

/-- `x19` at `base + 0x744` (Mode 2, block without backslash) from the streak `x19` before. -/
def utf8MidX19 (bytes : Fin 64 → UInt8) (x19 : BitVec 64) : BitVec 64 :=
  if hasNonAscii bytes then 0#64 else x19 + 1#64

/-- The mode in which an iteration over block `bytes` ends, when it starts at the loop head (or
    tail check) of mode `m` with streak `x19`, threshold `thresh` and UTF-8 carry `x24`, and the
    scanner is `escAfter` after the block. -/
def iterNext (m : Mode) (bytes : Fin 64 → UInt8) (escAfter : Bool)
    (x19 thresh x24 : BitVec 64) : Mode :=
  match m with
  | .nobs => nextMode .nobs bytes
  | .utf8 =>
    if hasBackslash bytes then .bs else utf8MidNext (utf8MidX19 bytes x19) thresh
  | .bs => bsMidNext bytes escAfter (bsMidX19 bytes x19 x24) thresh

/-- Postcondition of one iteration (block `n`) that ends in mode `m'`. -/
def IterPost (m' : Mode) (input : ByteArray) (lut out bmap extra spv x18v : BitVec 64)
    (n cap bcap : Nat) (F : SepProp) (s : State) : State → SepProp → Prop :=
  fun sf Pf => ∃ (arr' : Nat → BitVec 32) (bm' : Nat → BitVec 64) (r' : Fin 4 → BitVec 64)
      (thresh' stay' : BitVec 64),
    (Pf ⊢ LoopMem input lut out bmap extra spv cap bcap (n + 1) arr' bm' r' thresh' stay' ∗ F) ∧
    LoopState m' input lut out bmap spv x18v thresh' (n + 1) arr' bm' r' sf ∧
    sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1

/-! ## Mid-iteration states -/

/-- State at `.Lnobs_2mask` (Mode 0, block `n` is ASCII without backslash): class bytes in
    `v16..v19`, everything else still as at the Mode 0 loop head. -/
structure NobsMid (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (s : State) :
    Prop where
  core : CoreState input lut out bmap spv x18v thresh n arr bm r s
  mode : ModeInv .nobs input bmap n thresh s
  cls : ClsVecsNobs (blockBytes input n) (s.readVReg128 16#5) (s.readVReg128 17#5)
    (s.readVReg128 18#5) (s.readVReg128 19#5)
  ascii : hasNonAscii (blockBytes input n) = false
  nobs : hasBackslash (blockBytes input n) = false

/-- State at `.Lutf8_nobs_do_utf8` (Mode 2 body, entered from the Mode 2 loop or from Mode 0 via
    `.Lenter_utf8_nobs`): nibbles of block `n` in `v0..v7`, deferred UTF-8 carry for the first
    `n` blocks, `x26 = 64 n - 256` (sign-extended), streak `x19` below the threshold. -/
structure Utf8Entry (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (s : State) :
    Prop where
  core : CoreState input lut out bmap spv x18v thresh n arr bm r s
  nib : NibbleVecs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
    (s.readVReg128 2#5) (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5)
    (s.readVReg128 6#5) (s.readVReg128 7#5)
  esc : (stage1Blocks input n).2.escaped = false
  v11 : s.readVReg128 11#5 = splat8 0x0d#8
  v29 : s.readVReg128 29#5 = splat8 0x3c#8
  x26 : s.readReg64 .x26 = BitVec.ofInt 64 (64 * (n : Int) - 256)
  x19 : (s.readReg64 .x19).toNat < thresh.toNat
  utf8 : Utf8DeferredInv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5)
    (s.readVReg128 30#5)

/-- State at `base + 0x744` (Mode 2 two-mask Stage 1A; block `n` has no backslash and its
    bitmap word is already written): class bytes in `v0..v3`, deferred UTF-8 carry already
    advanced over block `n`, streak `x19` already updated (so `≤ thresh`; if it reached
    `thresh` the block was pure ASCII, hence the bounds on the saved high nibbles in `v13`). -/
structure Utf8Mid (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (s : State) :
    Prop where
  core : CoreState input lut out bmap spv x18v thresh n arr bm r s
  cls : ClsVecsNobs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
    (s.readVReg128 2#5) (s.readVReg128 3#5)
  nobs : hasBackslash (blockBytes input n) = false
  esc : (stage1Blocks input n).2.escaped = false
  v11 : s.readVReg128 11#5 = splat8 0x0d#8
  v29 : s.readVReg128 29#5 = splat8 0x3c#8
  x26 : s.readReg64 .x26 = BitVec.ofInt 64 (64 * (n : Int) - 256)
  x19 : (s.readReg64 .x19).toNat ≤ thresh.toNat
  v13 : thresh.toNat ≤ (s.readReg64 .x19).toNat →
    laneN (s.readVReg128 13#5) 13 < 15#8 ∧ laneN (s.readVReg128 13#5) 14 < 14#8 ∧
      laneN (s.readVReg128 13#5) 15 < 12#8
  bmN : bm n = blockBsMask (blockBytes input n)
  utf8 : Utf8DeferredInv (blocksList input (n + 1)) (s.readVReg128 12#5) (s.readVReg128 13#5)
    (s.readVReg128 30#5)

/-- State at `.Lbs_3mask` (Mode 1 three-mask Stage 1A, reached from the Mode 1 loop or by a
    switch out of Mode 0 / Mode 2): class bytes in `v0..v3`, Mode 1 constants, bitmap cursor
    `x26` at word `n`, UTF-8 carry already advanced over block `n`, `bs_start` already published
    (`firstBs`). The streak `x19` is `-1` (UTF-8 slow path ran) or below the threshold; whenever
    it could still reach the threshold after this block (`x19 ≠ 0`), no carry is pending. -/
structure BsMid (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (s : State) :
    Prop where
  core : CoreState input lut out bmap spv x18v thresh n arr bm r s
  cls : ClsVecsNobs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
    (s.readVReg128 2#5) (s.readVReg128 3#5)
  v11 : s.readVReg128 11#5 = splat32 64#32
  v29 : s.readVReg128 29#5 = splat8 0x5c#8
  v30 : s.readVReg128 30#5 = splat8 0x60#8
  v14 : s.readVReg128 14#5 = splat32 (baseIdxOf n)
  v15 : s.readVReg128 15#5 = splat32 (baseIdxOf n + 32#32)
  x26 : s.readReg64 .x26 = bmap + BitVec.ofNat 64 (8 * n)
  x19 : s.readReg64 .x19 = -1#64 ∨ (s.readReg64 .x19).toNat < thresh.toNat
  x24z : (s.readReg64 .x19).toNat < thresh.toNat → s.readReg64 .x19 ≠ 0#64 →
    s.readReg64 .x24 = 0#64
  shape : X24Shape (s.readReg64 .x24)
  firstBs : firstBsUpTo input (n + 1) ≠ (-1 : BitVec 64)
  utf8 : Utf8Inv (blocksList input (n + 1)) (s.readVReg128 12#5) (s.readVReg128 13#5)
    (s.readReg64 .x24)

/-! ## Facts about the next-mode functions -/

theorem iterNext_nobs (bytes : Fin 64 → UInt8) (escAfter : Bool) (x19 thresh x24 : BitVec 64) :
    iterNext .nobs bytes escAfter x19 thresh x24 = nextMode .nobs bytes := rfl

/-- A Mode 1 block entered with streak `0` and containing a backslash stays in Mode 1. -/
theorem bsMidNext_of_bs (bytes : Fin 64 → UInt8) (escAfter : Bool) (x19 thresh : BitVec 64)
    (h : hasBackslash bytes = true) : bsMidNext bytes escAfter x19 thresh = .bs := by
  simp [bsMidNext, h]

/-- A Mode 2 block with a non-ASCII byte stays in Mode 2 (`thresh ≥ 2`). -/
theorem utf8MidNext_zero (thresh : BitVec 64) (h : 2 ≤ thresh.toNat) :
    utf8MidNext 0#64 thresh = .utf8 := by
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  unfold utf8MidNext
  rw [h0, if_neg (by omega)]

end SimdJson.Proofs.Stage1Mid
