import SimdJson.Proofs.Stage1Compose
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Utf8State
import SimdJson.Proofs.Stage1Ring

/-!
# Unified 3-Mode + 4-Slot Ring Loop Invariant for `_simdjson_stage1_lut` (promoted `s1x`)

Single source of truth for all block proofs and whole-function composition:
* `blocksList input n`: the first `n` space-padded 64-byte blocks of `input`.
* `u64Buf`, `extraMem`, `s1xStack`: separation-logic predicates for the backslash bitmap,
  `extra` struct (`[extra + 0] = bmap`, `[extra + 8] = bs_start`), and s1x stack slots
  (`[sp + 32..63]` + `[sp + 296]`).
* `firstBsUpTo input n`: running minimum byte offset of the first block `< n` containing `'\\'`,
  or `-1#64` if none.
* `ModeInv m input bmap n thresh s`: mode-specific registers (`v11`, `v29`, `v30`, `v14`/`v15` or
  signed `x26`, `x19` streak bound, `escaped = false`, `firstBsUpTo ≠ -1` and `X24Shape` in
  Mode 1, and `Utf8Inv` vs `Utf8DeferredInv`).
* `LoopState`: full loop invariant at `loopHeadPC base m` and `tailCheckPC base m`.
* `DrainState`: invariant at `.Ldrain_ring` / `.Ldrain_loop`.
* `stage1Ret input`: specified return value (`-2`, `-1`, or structural index count).
-/

namespace SimdJson.Proofs.Stage1Loop

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring

/-- The bytes the machine has consumed after `n` iterations: the first `n` space-padded
    64-byte blocks of `input`. -/
def blocksList (input : ByteArray) : Nat → List UInt8
  | 0 => []
  | n + 1 => blocksList input n ++ List.ofFn (blockBytes input n)

/-! ## Backslash bitmap buffer, `extra` struct, and s1x stack slots -/

/-- Writable array of `cap` 64-bit words `bm 0, …, bm (cap - 1)` at `base`. -/
def u64Buf (base : BitVec 64) : (cap : Nat) → (Nat → BitVec 64) → SepProp
  | 0, _ => emp
  | cap + 1, bm => (base ↦₆₄ bm 0) ∗ u64Buf (base + 8#64) cap (fun i => bm (i + 1))

/-- Remainder of `u64Buf base cap bm` excluding cell `idx`. -/
def u64BufRest (base : BitVec 64) (cap idx : Nat) (bm : Nat → BitVec 64) : SepProp :=
  u64Buf base idx bm ∗
    u64Buf (base + BitVec.ofNat 64 (8 * (idx + 1))) (cap - (idx + 1)) (fun i => bm (idx + 1 + i))

theorem u64Buf_congr (base : BitVec 64) (cap : Nat) (f g : Nat → BitVec 64)
    (h : ∀ i, i < cap → f i = g i) : u64Buf base cap f = u64Buf base cap g := by
  induction cap generalizing base f g with
  | zero => rfl
  | succ cap ih =>
    simp only [u64Buf]
    rw [h 0 (by omega), ih (base + 8#64) (fun i => f (i + 1)) (fun i => g (i + 1))
      (fun i hi => h (i + 1) (by omega))]

theorem u64Buf_focus (base : BitVec 64) (cap idx : Nat) (bm : Nat → BitVec 64) (h : idx < cap) :
    u64Buf base cap bm =
      ((base + BitVec.ofNat 64 (8 * idx)) ↦₆₄ bm idx) ∗ u64BufRest base cap idx bm := by
  induction idx generalizing base cap bm with
  | zero =>
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [u64Buf, u64BufRest, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.succ_sub_one,
        BitVec.add_zero]
      have h8 : BitVec.ofNat 64 8 = 8#64 := rfl
      rw [h8, emp_sepConj]
      congr 2; funext i; congr 1; omega
  | succ idx ih =>
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [u64Buf, u64BufRest]
      rw [ih (base + 8#64) cap (fun i => bm (i + 1)) (by omega)]
      simp only [u64BufRest]
      have hadd1 : base + 8#64 + BitVec.ofNat 64 (8 * idx) =
          base + BitVec.ofNat 64 (8 * (idx + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hadd2 : base + 8#64 + BitVec.ofNat 64 (8 * (idx + 1)) =
          base + BitVec.ofNat 64 (8 * (idx + 1 + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hsub : cap - (idx + 1) = cap + 1 - (idx + 1 + 1) := by omega
      have hfun : (fun i => bm (idx + 1 + i + 1)) = (fun i => bm (idx + 1 + 1 + i)) := by
        funext i; congr 1; omega
      rw [hadd1, hadd2, hsub, hfun]
      ac_rfl

/-- Update cell `idx` of a `Nat → BitVec 64` function. -/
def u64Set (bm : Nat → BitVec 64) (idx : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = idx then v else bm i

theorem u64Buf_unfocus (base : BitVec 64) (cap idx : Nat) (bm : Nat → BitVec 64) (v : BitVec 64)
    (h : idx < cap) :
    ((base + BitVec.ofNat 64 (8 * idx)) ↦₆₄ v) ∗ u64BufRest base cap idx bm =
      u64Buf base cap (u64Set bm idx v) := by
  rw [u64Buf_focus base cap idx (u64Set bm idx v) h]
  simp only [u64Set, ↓reduceIte, u64BufRest]
  congr 1
  congr 1
  · exact u64Buf_congr base idx bm (fun i => if i = idx then v else bm i)
      (fun i hi => by simp [show i ≠ idx by omega])
  · exact u64Buf_congr _ _ (fun i => bm (idx + 1 + i))
      (fun i => if idx + 1 + i = idx then v else bm (idx + 1 + i))
      (fun i _ => by simp [show idx + 1 + i ≠ idx by omega])

/-- The 16-byte `extra` struct passed in `x4`:
    `[extra + 0]` holds the backslash bitmap pointer `bmap` (read-only),
    `[extra + 8]` holds `bs_start` (byte offset of first backslash block, or `-1`). -/
def extraMem (extra bmap bsStart : BitVec 64) : SepProp :=
  (extra ↦₆₄ bmap) ∗ ((extra + 8#64) ↦₆₄ bsStart)

/-- The 5 s1x stack slots in `[spv, spv + 304)` outside the ring, tail scratch, `tail_rem`,
    and callee-saved area:
    `[sp + 32] = bmap`, `[sp + 40] = extra`, `[sp + 48] = thresh`, `[sp + 56] = stayStart`,
    `[sp + 296] = out`. -/
def s1xStack (spv bmap extra thresh stayStart out : BitVec 64) : SepProp :=
  ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗
    ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayStart) ∗
    ((spv + 296#64) ↦₆₄ out)

/-! ## Running minimum first-backslash offset -/

/-- Running minimum byte offset of the first block `< n` containing a backslash (`'\\'`),
    or `-1#64` (`0xffffffffffffffff`) if no block `< n` contains a backslash. -/
def firstBsUpTo (input : ByteArray) : Nat → BitVec 64
  | 0 => (-1 : BitVec 64)
  | n + 1 =>
    if firstBsUpTo input n = (-1 : BitVec 64) then
      if hasBackslash (blockBytes input n) then BitVec.ofNat 64 (64 * n)
      else (-1 : BitVec 64)
    else firstBsUpTo input n

/-! ## Loop and drain invariants -/

/-- The only values the UTF-8 carry register `x24` ever holds: `0` (previous block ended on a
    complete sequence) or a value with bit 15 set (`0x8000 | A`, written by
    `orr x13, x13, #0x8000; csel x24, x13, xzr, hs`). Mode 1's ASCII fast-path test
    (`tst x15, #0x8888888888888888`) sees a pending carry exactly through that bit. -/
def X24Shape (x24 : BitVec 64) : Prop :=
  x24 = 0#64 ∨ x24 &&& 0x8000#64 = 0x8000#64

theorem X24Shape.zero : X24Shape 0#64 := Or.inl rfl

/-- Under `X24Shape`, the machine test `x24 & 0x8888… ≠ 0` is just `x24 ≠ 0`. -/
theorem X24Shape.test_iff {x24 : BitVec 64} (h : X24Shape x24) :
    x24 &&& 0x8888888888888888#64 ≠ 0#64 ↔ x24 ≠ 0#64 := by
  rcases h with h | h
  · subst h; decide
  · constructor
    · intro _ hz; subst hz; simp at h
    · intro _; bv_decide

/-- Mode-specific invariant at loop head / tail check after `n` blocks. -/
def ModeInv (m : Mode) (input : ByteArray) (bmap : BitVec 64) (n : Nat) (thresh : BitVec 64)
    (s : State) : Prop :=
  match m with
  | .nobs =>
    s.readVReg128 11#5 = splat8 0x0d#8 ∧
    s.readVReg128 29#5 = splat8 0x3c#8 ∧
    s.readVReg128 30#5 = splat32 64#32 ∧
    s.readVReg128 14#5 = splat32 (baseIdxOf n) ∧
    s.readVReg128 15#5 = splat32 (baseIdxOf n + 32#32) ∧
    s.readReg64 .x26 = bmap + BitVec.ofNat 64 (8 * n) ∧
    s.readReg64 .x19 = 0#64 ∧
    (stage1Blocks input n).2.escaped = false ∧
    s.readReg64 .x24 = 0#64 ∧
    Utf8Inv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5) 0#64
  | .utf8 =>
    s.readVReg128 11#5 = splat8 0x0d#8 ∧
    s.readVReg128 29#5 = splat8 0x3c#8 ∧
    s.readReg64 .x26 = BitVec.ofInt 64 (64 * (n : Int) - 256) ∧
    (s.readReg64 .x19).toNat < thresh.toNat ∧
    (stage1Blocks input n).2.escaped = false ∧
    Utf8DeferredInv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5)
      (s.readVReg128 30#5)
  | .bs =>
    s.readVReg128 11#5 = splat32 64#32 ∧
    s.readVReg128 29#5 = splat8 0x5c#8 ∧
    s.readVReg128 30#5 = splat8 0x60#8 ∧
    s.readVReg128 14#5 = splat32 (baseIdxOf n) ∧
    s.readVReg128 15#5 = splat32 (baseIdxOf n + 32#32) ∧
    s.readReg64 .x26 = bmap + BitVec.ofNat 64 (8 * n) ∧
    (s.readReg64 .x19).toNat < thresh.toNat ∧
    firstBsUpTo input n ≠ (-1 : BitVec 64) ∧
    Utf8Inv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5) (s.readReg64 .x24) ∧
    X24Shape (s.readReg64 .x24)

/-- Unified register + output + bitmap + ring invariant after `n` blocks have been pushed by
    Stage 1A (and `n - 4` blocks flattened into `arr`). Holds at `loopHeadPC base m` and
    `tailCheckPC base m`. -/
structure LoopState (m : Mode) (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64)
    (n : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (s : State) : Prop where
  consts : CommonConsts lut s
  sp  : s.sp = spv
  x18 : s.readReg64 .x18 = x18v
  threshLo : 2 ≤ thresh.toNat
  threshHi : thresh.toNat ≤ 64
  escaped : s.readReg64 .x21 = encEsc (stage1Blocks input n).2.escaped
  inString : s.readReg64 .x22 = encInStr (stage1Blocks input n).2.inString
  prevWasScalar : s.readReg64 .x23 = encScalar (stage1Blocks input n).2.prevWasScalar
  ring : RingState input n r (s.readReg64 .x16)
  x2  : s.readReg64 .x2 = out + BitVec.ofNat 64 (4 * (stage1Blocks input (n - 4)).1.length)
  written : ∀ j (hj : j < (stage1Blocks input (n - 4)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input (n - 4)).1[j])
  bmapWritten : ∀ b, b < n → bm b = blockBsMask (blockBytes input b)
  mode : ModeInv m input bmap n thresh s

/-- Invariant at `.Ldrain_ring` / `.Ldrain_loop` after all `n` blocks have been pushed and
    `k ∈ 0..4` ring slots have been drained (leaving `4 - k` iterations). Note `r` is never
    written during drain, and `out` lives on the stack at `[spv + 296]`. -/
structure DrainState (input : ByteArray) (lut out spv x18v : BitVec 64) (n k : Nat)
    (arr : Nat → BitVec 32) (r : Fin 4 → BitVec 64) (s : State) : Prop where
  sp  : s.sp = spv
  x18 : s.readReg64 .x18 = x18v
  x28 : s.readReg64 .x28 = lut
  inString : s.readReg64 .x22 = encInStr (stage1Blocks input n).2.inString
  utf8 : Utf8Inv (blocksList input n) (s.readVReg128 12#5) (s.readVReg128 13#5) (s.readReg64 .x24)
  x16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + k) % 4))
  slots : ∀ j : Fin 4, r ⟨(n + j.val) % 4, by omega⟩ = ringMask input (n + j.val)
  v14 : s.readVReg128 14#5 = splat32 (baseIdxOf (n + k))
  v15 : s.readVReg128 15#5 = splat32 (baseIdxOf (n + k) + 32#32)
  x2  : s.readReg64 .x2 = out + BitVec.ofNat 64 (4 * (stage1Blocks input ((n + k) - 4)).1.length)
  written : ∀ j (hj : j < (stage1Blocks input ((n + k) - 4)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input ((n + k) - 4)).1[j])

/-- Entering `.Ldrain_ring` directly from Mode 0 (`.nobs`) or Mode 1 (`.bs`). -/
theorem drainState_of_nobs {input : ByteArray} {lut out bmap spv x18v thresh : BitVec 64} {n : Nat}
    {arr : Nat → BitVec 32} {bm : Nat → BitVec 64} {r : Fin 4 → BitVec 64} {s : State}
    (h : LoopState .nobs input lut out bmap spv x18v thresh n arr bm r s) :
    DrainState input lut out spv x18v n 0 arr r s where
  sp := h.sp
  x18 := h.x18
  x28 := h.consts.x28
  inString := h.inString
  utf8 := by
    obtain ⟨_, _, _, _, _, _, _, _, h24, hu⟩ := h.mode
    rw [h24]; exact hu
  x16 := by simpa using h.ring.idx
  slots := h.ring.slots
  v14 := by simpa using h.mode.2.2.2.1
  v15 := by simpa using h.mode.2.2.2.2.1
  x2 := by simpa using h.x2
  written := by simpa using h.written

theorem drainState_of_bs {input : ByteArray} {lut out bmap spv x18v thresh : BitVec 64} {n : Nat}
    {arr : Nat → BitVec 32} {bm : Nat → BitVec 64} {r : Fin 4 → BitVec 64} {s : State}
    (h : LoopState .bs input lut out bmap spv x18v thresh n arr bm r s) :
    DrainState input lut out spv x18v n 0 arr r s where
  sp := h.sp
  x18 := h.x18
  x28 := h.consts.x28
  inString := h.inString
  utf8 := h.mode.2.2.2.2.2.2.2.2.1
  x16 := by simpa using h.ring.idx
  slots := h.ring.slots
  v14 := by simpa using h.mode.2.2.2.1
  v15 := by simpa using h.mode.2.2.2.2.1
  x2 := by simpa using h.x2
  written := by simpa using h.written

/-- The specified return value of `simdjson_stage1_lut`: `-2` on invalid UTF-8, else `-1` if
    the input ends inside a string, else the number of structural indices. -/
def stage1Ret (input : ByteArray) : BitVec 64 :=
  if isValidUtf8 input = false then BitVec.ofInt 64 (-2)
  else if (stage1IndexGlobal input).unclosedString = true then BitVec.ofInt 64 (-1)
  else BitVec.ofNat 64 (stage1IndexGlobal input).indices.size

end SimdJson.Proofs.Stage1Loop
