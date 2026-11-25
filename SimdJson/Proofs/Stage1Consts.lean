import SimdJson.Proofs.NeonSteps
import SimdJson.Proofs.Stage1Compose
import SimdJson.Proofs.Stage1Frame
import SimdJson.Generated.Stage1Labels

/-!
# Loop-Invariant Constants, 3-Mode Vocabulary, and Shared Predicates for `_simdjson_stage1_lut`

Shared Layer-0 vocabulary for all block proofs of the 3-mode ring-buffered Stage 1 kernel:
* `CommonConsts lutBase s`: registers held constant across all three modes (`nobs`, `utf8`, `bs`).
* `Mode`, `hasNonAscii`, `hasBackslash`, `nextMode`, `modeAt`: deterministic mode transition function.
* `loopHeadPC`, `processPC`, `tailCheckPC`, `baseIdxOf`: per-mode code addresses and ring-delayed base index.
* `NibbleVecs`, `ClsVecsNobs`, `RawBlockVecs`, `encEsc`, `encInStr`, `encScalar`: block data encodings.
-/

namespace SimdJson.Proofs.Stage1Consts

open Arm64 SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Compose
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

/-! ## SIMD LUT constants -/

/-- `v8`: UTF-8 `byte_1_high` table (bit 0 ↔ 5 swapped). -/
def utf8Tbl1HiVec : BitVec 128 := 0xe02c203001010101#64 ++ 0x0202020202020202#64

/-- `v9`: UTF-8 `byte_1_low` table. -/
def utf8Tbl1LoVec : BitVec 128 := 0xe3e3ebe3e3e3e3e3#64 ++ 0xe3e3e363232333b7#64

/-- `v10`: UTF-8 `byte_2_high` table (bit 0 ↔ 5 swapped). -/
def utf8Tbl2HiVec : BitVec 128 := 0x202020205b5b5797#64 ++ 0x2020202020202020#64

/-- `v26` (legacy 7-bit low-nibble table, kept for `Stage1Block` compatibility). -/
def lowTblVec : BitVec 128 := 0x0000114410090100#64 ++ 0x0000000000200002#64

/-- `v27` (legacy 7-bit high-nibble table, kept for `Stage1Block` compatibility). -/
def highTblVec : BitVec 128 := 0x0000000000000000#64 ++ 0x1000500008260001#64

/-- `v26`: 3-mode low-nibble class table (bit 7 = 1 on every lane to pass non-ASCII bit from `v27`). -/
def lowTblVecNobs : BitVec 128 := 0x808091c490898180#64 ++ 0x8080808080a08082#64

/-- `v27`: 3-mode high-nibble class table (bit 7 = 0x80 on lanes 8..15 for non-ASCII detection). -/
def highTblVecNobs : BitVec 128 := 0x8080808080808080#64 ++ 0x1000500008260001#64

private theorem lowTblNobs_lookup (x : BitVec 8) (hx : x.toNat < 16) :
    (if h : x.toNat < 16 then lane8 lowTblVecNobs ⟨x.toNat, h⟩ else 0#8) = lowTblNobs x := by
  revert x hx; decide

private theorem highTblNobs_lookup (x : BitVec 8) (hx : x.toNat < 16) :
    (if h : x.toNat < 16 then lane8 highTblVecNobs ⟨x.toNat, h⟩ else 0#8) = highTblNobs x := by
  revert x hx; decide

/-- `tbl v, {v26}, v` is lane-wise `lowTblNobs` on nibble lanes (`< 16`). -/
theorem lane8_tbl16_lowTblVecNobs (v : BitVec 128) (i : Fin 16) (hx : (lane8 v i).toNat < 16) :
    lane8 (tbl16 lowTblVecNobs v) i = lowTblNobs (lane8 v i) := by
  rw [lane8_tbl16]; exact lowTblNobs_lookup _ hx

/-- `tbl v, {v27}, v` is lane-wise `highTblNobs` on nibble lanes (`< 16`). -/
theorem lane8_tbl16_highTblVecNobs (v : BitVec 128) (i : Fin 16) (hx : (lane8 v i).toNat < 16) :
    lane8 (tbl16 highTblVecNobs v) i = highTblNobs (lane8 v i) := by
  rw [lane8_tbl16]; exact highTblNobs_lookup _ hx

/-- The 3-mode class vector of a 16-byte chunk from high-nibble `h` and low-nibble `l`. -/
def clsVecNobs (h l : BitVec 128) : BitVec 128 :=
  tbl16 highTblVecNobs h &&& tbl16 lowTblVecNobs l

theorem lane8_clsVecNobs (h l : BitVec 128) (b : BitVec 8) (i : Fin 16)
    (hh : lane8 h i = b >>> 4) (hl : lane8 l i = b &&& 0x0f#8) :
    lane8 (clsVecNobs h l) i = dualNibbleClsNobs b := by
  have hhi : (lane8 h i).toNat < 16 := by rw [hh]; bv_omega
  have hlo : (lane8 l i).toNat < 16 := by
    rw [hl]; exact (by decide : ∀ x : BitVec 8, (x &&& 0x0f#8).toNat < 16) b
  rw [clsVecNobs, lane8_and, lane8_tbl16_highTblVecNobs _ _ hhi,
    lane8_tbl16_lowTblVecNobs _ _ hlo, hh, hl, dualNibbleClsNobs, BitVec.and_comm]

/-! ## Constants invariant across ALL 3 modes -/

/-- Registers that hold loop-invariant constants across ALL three modes (`nobs`, `utf8`, `bs`),
    from the end of setup until `.Lfinish`. -/
structure CommonConsts (lutBase : BitVec 64) (s : State) : Prop where
  v8  : s.readVReg128 8#5  = utf8Tbl1HiVec
  v9  : s.readVReg128 9#5  = utf8Tbl1LoVec
  v10 : s.readVReg128 10#5 = utf8Tbl2HiVec
  v24 : s.readVReg128 24#5 = bitMaskVec
  v25 : s.readVReg128 25#5 = splat8 0x0f#8
  v26 : s.readVReg128 26#5 = lowTblVecNobs
  v27 : s.readVReg128 27#5 = highTblVecNobs
  v28 : s.readVReg128 28#5 = splat8 0x1f#8
  v31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128
  x25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64
  x29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64
  x28 : s.readReg64 (.gpr 28#5) = lutBase
  x27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64
  x30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64
  x20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64

def commonConstGprs : List Reg := [.x20, .x25, .x27, .x28, .x29, .x30]
def commonConstVregs : List (BitVec 5) := [8#5, 9#5, 10#5, 24#5, 25#5, 26#5, 27#5, 28#5, 31#5]

theorem CommonConsts.of_frame {lutBase : BitVec 64} {s sf : State}
    (hc : CommonConsts lutBase s)
    (hg : GprsEq commonConstGprs s sf) (hv : VregsEq commonConstVregs s sf) :
    CommonConsts lutBase sf where
  v8  := (hv 8#5  (by decide)).trans hc.v8
  v9  := (hv 9#5  (by decide)).trans hc.v9
  v10 := (hv 10#5 (by decide)).trans hc.v10
  v24 := (hv 24#5 (by decide)).trans hc.v24
  v25 := (hv 25#5 (by decide)).trans hc.v25
  v26 := (hv 26#5 (by decide)).trans hc.v26
  v27 := (hv 27#5 (by decide)).trans hc.v27
  v28 := (hv 28#5 (by decide)).trans hc.v28
  v31 := (hv 31#5 (by decide)).trans hc.v31
  x25 := (hg .x25 (by simp [commonConstGprs])).trans hc.x25
  x29 := (hg .x29 (by simp [commonConstGprs])).trans hc.x29
  x28 := (hg .x28 (by simp [commonConstGprs])).trans hc.x28
  x27 := (hg .x27 (by simp [commonConstGprs])).trans hc.x27
  x30 := (hg .x30 (by simp [commonConstGprs])).trans hc.x30
  x20 := (hg .x20 (by simp [commonConstGprs])).trans hc.x20

/-! ## Sticky 3-mode transition system -/

/-- The three sticky execution modes of `_simdjson_stage1_lut`. -/
inductive Mode where
  | nobs  -- Mode 0: pure ASCII, no backslashes seen yet (2-mask Stage 1A + LUT flatten)
  | utf8  -- Mode 2: non-ASCII seen, no backslashes seen yet (UTF-8 + 2-mask + bidir8 CTZ)
  | bs    -- Mode 1: backslash seen (full 3-mask Stage 1A + UTF-8 fast/slow + LUT flatten)
  deriving DecidableEq, Repr

/-- Does a 64-byte block contain any non-ASCII byte (`≥ 0x80`)? -/
def hasNonAscii (bytes : Fin 64 → UInt8) : Bool :=
  (List.finRange 64).any (fun i => 0x80 ≤ bytes i)

/-- Does a 64-byte block contain any backslash (`0x5c`)? -/
def hasBackslash (bytes : Fin 64 → UInt8) : Bool :=
  (List.finRange 64).any (fun i => bytes i == 0x5c)

theorem hasNonAscii_eq_false_iff (bytes : Fin 64 → UInt8) :
    hasNonAscii bytes = false ↔ ∀ i : Fin 64, bytes i ≤ 0x7f := by
  simp only [hasNonAscii, List.any_eq_false, List.mem_finRange, true_implies,
    decide_eq_true_eq, UInt8.le_iff_toNat_le]
  constructor
  · intro h i; have := h i; change ¬(128 ≤ (bytes i).toNat) at this; change (bytes i).toNat ≤ 127; omega
  · intro h i; have := h i; change (bytes i).toNat ≤ 127 at this; change ¬(128 ≤ (bytes i).toNat); omega

theorem hasBackslash_eq_false_iff (bytes : Fin 64 → UInt8) :
    hasBackslash bytes = false ↔ ∀ i : Fin 64, bytes i ≠ 0x5c := by
  simp only [hasBackslash, List.any_eq_false, List.mem_finRange, true_implies,
    beq_iff_eq]

/-- Deterministic next mode after processing `bytes` starting in mode `m`. -/
def nextMode (m : Mode) (bytes : Fin 64 → UInt8) : Mode :=
  match m with
  | .nobs =>
    if hasNonAscii bytes then
      if hasBackslash bytes then .bs else .utf8
    else if hasBackslash bytes then .bs else .nobs
  | .utf8 =>
    if hasBackslash bytes then .bs else .utf8
  | .bs => .bs

/-- Mode of the machine after processing the first `n` blocks of `input`. -/
def modeAt (input : ByteArray) : Nat → Mode
  | 0 => .nobs
  | n + 1 => nextMode (modeAt input n) (blockBytes input n)

/-- Loop head PC for mode `m`. -/
def loopHeadPC (base : BitVec 64) : Mode → BitVec 64
  | .nobs => base + Stage1Labels.main_loop
  | .utf8 => base + Stage1Labels.utf8_nobs_loop
  | .bs   => base + Stage1Labels.bs_loop

/-- Block-processing PC (with 64 raw bytes already in `q0..q3`) for mode `m`. -/
def processPC (base : BitVec 64) : Mode → BitVec 64
  | .nobs => base + Stage1Labels.process_nobs
  | .utf8 => base + Stage1Labels.process_utf8_nobs
  | .bs   => base + Stage1Labels.process_bs

/-- Tail-check PC for mode `m`. -/
def tailCheckPC (base : BitVec 64) : Mode → BitVec 64
  | .nobs => base + Stage1Labels.tail_check_nobs
  | .utf8 => base + Stage1Labels.tail_check_utf8
  | .bs   => base + Stage1Labels.tail_check_bs

/-- Ring-delayed 32-bit base index at block `n`: `64 * n - 256` (wraps mod `2^32`).
    For `n ≥ 4`, this equals `BitVec.ofNat 32 (64 * (n - 4))`. -/
def baseIdxOf (n : Nat) : BitVec 32 := BitVec.ofNat 32 (64 * n) - 256#32

theorem baseIdxOf_zero : baseIdxOf 0 = BitVec.ofInt 32 (-256) := by decide

theorem baseIdxOf_succ (n : Nat) : baseIdxOf (n + 1) = baseIdxOf n + 64#32 := by
  unfold baseIdxOf
  have h : BitVec.ofNat 32 (64 * (n + 1)) = BitVec.ofNat 32 (64 * n) + 64#32 := by
    rw [show 64 * (n + 1) = 64 * n + 64 by omega, BitVec.ofNat_add]
  rw [h]; bv_omega

theorem baseIdxOf_ge4 {n : Nat} (hn : 4 ≤ n) :
    baseIdxOf n = BitVec.ofNat 32 (64 * (n - 4)) := by
  unfold baseIdxOf
  have h : 64 * n = 64 * (n - 4) + 256 := by omega
  rw [h, BitVec.ofNat_add]
  change BitVec.ofNat 32 (64 * (n - 4)) + 256#32 - 256#32 = _
  bv_omega

/-! ## Block data and scalar-state encodings -/

/-- `x21`: carried `escaped` flag (`0` or `1`). -/
def encEsc (b : Bool) : BitVec 64 := if b then 1#64 else 0#64
/-- `x22`: carried `inString` mask (`0` or `-1`). -/
def encInStr (b : Bool) : BitVec 64 := if b then 0xffffffffffffffff#64 else 0#64
/-- `x23`: carried `prevWasScalar` flag (`0` or `1`). -/
def encScalar (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- Raw 64-byte block held in `v0..v3` right after `ldp q0, q1; ldp q2, q3`. -/
structure RawBlockVecs (bytes : Fin 64 → UInt8) (q0 q1 q2 q3 : BitVec 128) : Prop where
  b0 : ∀ i : Fin 16, lane8 q0 i = (bytes ⟨i.val, by omega⟩).toBitVec
  b1 : ∀ i : Fin 16, lane8 q1 i = (bytes ⟨16 + i.val, by omega⟩).toBitVec
  b2 : ∀ i : Fin 16, lane8 q2 i = (bytes ⟨32 + i.val, by omega⟩).toBitVec
  b3 : ∀ i : Fin 16, lane8 q3 i = (bytes ⟨48 + i.val, by omega⟩).toBitVec

/-- High and low nibbles of a 64-byte block held in `h0..h3` and `l0..l3`. -/
structure NibbleVecs (bytes : Fin 64 → UInt8) (h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128) : Prop where
  hi0 : ∀ i : Fin 16, lane8 h0 i = (bytes ⟨i.val, by omega⟩).toBitVec >>> 4
  hi1 : ∀ i : Fin 16, lane8 h1 i = (bytes ⟨16 + i.val, by omega⟩).toBitVec >>> 4
  hi2 : ∀ i : Fin 16, lane8 h2 i = (bytes ⟨32 + i.val, by omega⟩).toBitVec >>> 4
  hi3 : ∀ i : Fin 16, lane8 h3 i = (bytes ⟨48 + i.val, by omega⟩).toBitVec >>> 4
  lo0 : ∀ i : Fin 16, lane8 l0 i = (bytes ⟨i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo1 : ∀ i : Fin 16, lane8 l1 i = (bytes ⟨16 + i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo2 : ∀ i : Fin 16, lane8 l2 i = (bytes ⟨32 + i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo3 : ∀ i : Fin 16, lane8 l3 i = (bytes ⟨48 + i.val, by omega⟩).toBitVec &&& 0x0f#8

/-- 3-mode class bytes (`dualNibbleClsNobs`) of a 64-byte block held in `c0..c3`. -/
structure ClsVecsNobs (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128) : Prop where
  c0 : ∀ i : Fin 16, lane8 c0 i = dualNibbleClsNobs (bytes ⟨i.val, by omega⟩).toBitVec
  c1 : ∀ i : Fin 16, lane8 c1 i = dualNibbleClsNobs (bytes ⟨16 + i.val, by omega⟩).toBitVec
  c2 : ∀ i : Fin 16, lane8 c2 i = dualNibbleClsNobs (bytes ⟨32 + i.val, by omega⟩).toBitVec
  c3 : ∀ i : Fin 16, lane8 c3 i = dualNibbleClsNobs (bytes ⟨48 + i.val, by omega⟩).toBitVec

theorem ClsVecsNobs.of_nibbles {bytes : Fin 64 → UInt8} {h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128}
    (hn : NibbleVecs bytes h0 h1 h2 h3 l0 l1 l2 l3) :
    ClsVecsNobs bytes (clsVecNobs h0 l0) (clsVecNobs h1 l1) (clsVecNobs h2 l2) (clsVecNobs h3 l3) where
  c0 i := lane8_clsVecNobs h0 l0 _ i (hn.hi0 i) (hn.lo0 i)
  c1 i := lane8_clsVecNobs h1 l1 _ i (hn.hi1 i) (hn.lo1 i)
  c2 i := lane8_clsVecNobs h2 l2 _ i (hn.hi2 i) (hn.lo2 i)
  c3 i := lane8_clsVecNobs h3 l3 _ i (hn.hi3 i) (hn.lo3 i)

end SimdJson.Proofs.Stage1Consts
