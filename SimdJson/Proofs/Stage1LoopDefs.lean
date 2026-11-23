import SimdJson.Proofs.Stage1Compose
import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.Utf8Asm

/-!
# Main-Loop Invariant Vocabulary for `_simdjson_stage1_lut`

Shared definitions for the loop and whole-function proofs: the bytes consumed after `n`
iterations, the register invariant at the loop head, and the specified return value.
-/

namespace SimdJson.Proofs.Stage1Loop

open Arm64 SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Stage1AAsm (encEsc encInStr encScalar)
open SimdJson.Proofs.Utf8Asm (Utf8Inv)

/-- The bytes the machine has consumed after `n` iterations: the first `n` space-padded
    64-byte blocks of `input`. -/
def blocksList (input : ByteArray) : Nat → List UInt8
  | 0 => []
  | n + 1 => blocksList input n ++ List.ofFn (blockBytes input n)

/-- Register invariant after `n` blocks have been fully processed (holds at the loop head
    `.Lmain_loop` and at `.Ltail_check`). `arr` is the current content of the output buffer. -/
structure LoopState (input : ByteArray) (lut out spv x18v : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (s : State) : Prop where
  consts : LoopConsts lut s
  sp  : s.sp = spv
  x18 : s.readReg64 .x18 = x18v
  x19 : s.readReg64 .x19 = out
  escaped : s.readReg64 .x21 = encEsc (stage1Blocks input n).2.escaped
  inString : s.readReg64 .x22 = encInStr (stage1Blocks input n).2.inString
  prevWasScalar : s.readReg64 .x23 = encScalar (stage1Blocks input n).2.prevWasScalar
  x2  : s.readReg64 .x2 = out + BitVec.ofNat 64 (4 * (stage1Blocks input n).1.length)
  written : ∀ j (hj : j < (stage1Blocks input n).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input n).1[j])
  v14 : s.readVReg128 14#5 = splat32 (BitVec.ofNat 32 (64 * n))
  v15 : s.readVReg128 15#5 = splat32 (BitVec.ofNat 32 (64 * n + 32))
  utf8 : Utf8Inv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5)
      (s.readReg64 .x24)

/-- The specified return value of `simdjson_stage1_lut`: `-2` on invalid UTF-8, else `-1` if
    the input ends inside a string, else the number of structural indices. -/
def stage1Ret (input : ByteArray) : BitVec 64 :=
  if isValidUtf8 input = false then BitVec.ofInt 64 (-2)
  else if (stage1IndexGlobal input).unclosedString = true then BitVec.ofInt 64 (-1)
  else BitVec.ofNat 64 (stage1IndexGlobal input).indices.size

end SimdJson.Proofs.Stage1Loop
