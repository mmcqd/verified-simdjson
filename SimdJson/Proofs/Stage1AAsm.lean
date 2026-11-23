import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage1Math
import SimdJson.Proofs.NeonSteps
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Stage1Frame
import SimdJson.Generated.Stage1Labels

/-!
# Stage 1A machine code = `stage1BlockStep`

The straight-line block `.Lstage1a_after_nibbles` of `_simdjson_stage1_lut`
(`base + Stage1Labels.stage1a_after_nibbles` up to, not including,
`base + Stage1Labels.stage1b`) turns the 64 high / low nibbles held in
`v0..v3` / `v4..v7` and the carried scanner state in `x21` / `x22` / `x23` into the structural
bitmask `x10` and the next carried state, exactly as the byte-by-byte reference
`SimdJson.Spec.stage1BlockStep` prescribes.
-/

namespace SimdJson.Proofs.Stage1AAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x19c → 0x2d8]

/-! ## Part 1: the dual-nibble `tbl` classification -/

private theorem lowTbl_lookup (x : BitVec 8) :
    (if h : x.toNat < 16 then lane8 lowTblVec ⟨x.toNat, h⟩ else 0#8) = lowTbl x := by
  revert x; decide

private theorem highTbl_lookup (x : BitVec 8) :
    (if h : x.toNat < 16 then lane8 highTblVec ⟨x.toNat, h⟩ else 0#8) = highTbl x := by
  revert x; decide

/-- `tbl v, {v26}, v` is a lane-wise `lowTbl`. -/
theorem lane8_tbl16_lowTblVec (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 lowTblVec v) i = lowTbl (lane8 v i) := by
  rw [lane8_tbl16]; exact lowTbl_lookup _

/-- `tbl v, {v27}, v` is a lane-wise `highTbl`. -/
theorem lane8_tbl16_highTblVec (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 highTblVec v) i = highTbl (lane8 v i) := by
  rw [lane8_tbl16]; exact highTbl_lookup _

/-- The class vector of one 16-byte chunk, from its high-nibble vector `h` and low-nibble
    vector `l`: `tbl {v27}, h` AND `tbl {v26}, l`. -/
def clsVec (h l : BitVec 128) : BitVec 128 := tbl16 highTblVec h &&& tbl16 lowTblVec l

theorem lane8_clsVec (h l : BitVec 128) (b : BitVec 8) (i : Fin 16)
    (hh : lane8 h i = b >>> 4) (hl : lane8 l i = b &&& 0x0f#8) :
    lane8 (clsVec h l) i = dualNibbleCls b := by
  rw [clsVec, lane8_and, lane8_tbl16_highTblVec, lane8_tbl16_lowTblVec, hh, hl, dualNibbleCls,
    BitVec.and_comm]

/-! ## Part 2: the three movemasks -/

/-- `v4 ← addp` tree over the `M0` (`cmtst #0x1f`) and `M1` (`cmtst #0x5c`) compare results:
    lane 0 is `M0`, lane 1 is `M1`. -/
def mask01Vec (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16
    (addp16
      (addp16 (cmtst16 c0 (splat8 0x1f#8) &&& bitMaskVec) (cmtst16 c1 (splat8 0x1f#8) &&& bitMaskVec))
      (addp16 (cmtst16 c2 (splat8 0x1f#8) &&& bitMaskVec) (cmtst16 c3 (splat8 0x1f#8) &&& bitMaskVec)))
    (addp16
      (addp16 (cmtst16 c0 (splat8 0x5c#8) &&& bitMaskVec) (cmtst16 c1 (splat8 0x5c#8) &&& bitMaskVec))
      (addp16 (cmtst16 c2 (splat8 0x5c#8) &&& bitMaskVec) (cmtst16 c3 (splat8 0x5c#8) &&& bitMaskVec)))

/-- `v20 ← addp` tree over the `M2` (`cmtst #0x60`) compare results: lane 0 is `M2`. -/
def mask2Vec (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16
    (addp16
      (addp16 (cmtst16 c0 (splat8 0x60#8) &&& bitMaskVec) (cmtst16 c1 (splat8 0x60#8) &&& bitMaskVec))
      (addp16 (cmtst16 c2 (splat8 0x60#8) &&& bitMaskVec) (cmtst16 c3 (splat8 0x60#8) &&& bitMaskVec)))
    (addp16
      (addp16 (cmtst16 c0 (splat8 0x60#8) &&& bitMaskVec) (cmtst16 c1 (splat8 0x60#8) &&& bitMaskVec))
      (addp16 (cmtst16 c2 (splat8 0x60#8) &&& bitMaskVec) (cmtst16 c3 (splat8 0x60#8) &&& bitMaskVec)))

private theorem lane8_cmtst_cls (c : BitVec 128) (k b : BitVec 8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleCls b) :
    lane8 (cmtst16 c (splat8 k)) i = if (dualNibbleCls b &&& k) != 0#8 then 0xff#8 else 0#8 := by
  rw [lane8_cmtst16, lane8_splat8, hc]

/-- The nibble vectors of a 64-byte block: `h c` / `l c` hold the high / low nibbles of bytes
    `16 * c .. 16 * c + 15`. -/
structure NibbleVecs (bytes : Fin 64 → UInt8) (h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128) : Prop where
  hi0 : ∀ i : Fin 16, lane8 h0 i = (bytes ⟨i.val, by omega⟩).toBitVec >>> 4
  hi1 : ∀ i : Fin 16, lane8 h1 i = (bytes ⟨16 + i.val, by omega⟩).toBitVec >>> 4
  hi2 : ∀ i : Fin 16, lane8 h2 i = (bytes ⟨32 + i.val, by omega⟩).toBitVec >>> 4
  hi3 : ∀ i : Fin 16, lane8 h3 i = (bytes ⟨48 + i.val, by omega⟩).toBitVec >>> 4
  lo0 : ∀ i : Fin 16, lane8 l0 i = (bytes ⟨i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo1 : ∀ i : Fin 16, lane8 l1 i = (bytes ⟨16 + i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo2 : ∀ i : Fin 16, lane8 l2 i = (bytes ⟨32 + i.val, by omega⟩).toBitVec &&& 0x0f#8
  lo3 : ∀ i : Fin 16, lane8 l3 i = (bytes ⟨48 + i.val, by omega⟩).toBitVec &&& 0x0f#8

/-- The three 64-bit class bitmasks that `fmov x6, d4; umov x14, v4.d[1]; fmov x15, d20`
    extract are `packBits64 clsM0/1/2` of the block. -/
theorem masks_eq (bytes : Fin 64 → UInt8) (h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128)
    (hn : NibbleVecs bytes h0 h1 h2 h3 l0 l1 l2 l3) :
    lane64 (mask01Vec (clsVec h0 l0) (clsVec h1 l1) (clsVec h2 l2) (clsVec h3 l3)) 0 =
        packBits64 (fun i => clsM0 (bytes i).toBitVec) ∧
    lane64 (mask01Vec (clsVec h0 l0) (clsVec h1 l1) (clsVec h2 l2) (clsVec h3 l3)) 1 =
        packBits64 (fun i => clsM1 (bytes i).toBitVec) ∧
    lane64 (mask2Vec (clsVec h0 l0) (clsVec h1 l1) (clsVec h2 l2) (clsVec h3 l3)) 0 =
        packBits64 (fun i => clsM2 (bytes i).toBitVec) := by
  have c0 := fun i => lane8_clsVec h0 l0 _ i (hn.hi0 i) (hn.lo0 i)
  have c1 := fun i => lane8_clsVec h1 l1 _ i (hn.hi1 i) (hn.lo1 i)
  have c2 := fun i => lane8_clsVec h2 l2 _ i (hn.hi2 i) (hn.lo2 i)
  have c3 := fun i => lane8_clsVec h3 l3 _ i (hn.hi3 i) (hn.lo3 i)
  have hb := neon_movemask_bulk
    (cmtst16 (clsVec h0 l0) (splat8 0x1f#8)) (cmtst16 (clsVec h1 l1) (splat8 0x1f#8))
    (cmtst16 (clsVec h2 l2) (splat8 0x1f#8)) (cmtst16 (clsVec h3 l3) (splat8 0x1f#8))
    (cmtst16 (clsVec h0 l0) (splat8 0x5c#8)) (cmtst16 (clsVec h1 l1) (splat8 0x5c#8))
    (cmtst16 (clsVec h2 l2) (splat8 0x5c#8)) (cmtst16 (clsVec h3 l3) (splat8 0x5c#8))
    (fun i => clsM0 (bytes i).toBitVec) (fun i => clsM1 (bytes i).toBitVec)
    (fun i => lane8_cmtst_cls _ _ _ i (c0 i)) (fun i => lane8_cmtst_cls _ _ _ i (c1 i))
    (fun i => lane8_cmtst_cls _ _ _ i (c2 i)) (fun i => lane8_cmtst_cls _ _ _ i (c3 i))
    (fun i => lane8_cmtst_cls _ _ _ i (c0 i)) (fun i => lane8_cmtst_cls _ _ _ i (c1 i))
    (fun i => lane8_cmtst_cls _ _ _ i (c2 i)) (fun i => lane8_cmtst_cls _ _ _ i (c3 i))
  have hs := neon_movemask_single
    (cmtst16 (clsVec h0 l0) (splat8 0x60#8)) (cmtst16 (clsVec h1 l1) (splat8 0x60#8))
    (cmtst16 (clsVec h2 l2) (splat8 0x60#8)) (cmtst16 (clsVec h3 l3) (splat8 0x60#8))
    (fun i => clsM2 (bytes i).toBitVec)
    (fun i => lane8_cmtst_cls _ _ _ i (c0 i)) (fun i => lane8_cmtst_cls _ _ _ i (c1 i))
    (fun i => lane8_cmtst_cls _ _ _ i (c2 i)) (fun i => lane8_cmtst_cls _ _ _ i (c3 i))
  exact ⟨hb.1, hb.2, hs⟩

/-! ## Part 3: the scalar tail -/

/-- `x21`: carried `escaped` flag (`lsr x21, x11, #63`). -/
def encEsc (b : Bool) : BitVec 64 := if b then 1#64 else 0#64
/-- `x22`: carried `inString` mask (`asr x22, x7, #63`). -/
def encInStr (b : Bool) : BitVec 64 := if b then 0xffffffffffffffff#64 else 0#64
/-- `x23`: carried `prevWasScalar` flag (`lsr x23, x8, #63`). -/
def encScalar (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-! ## Register-frame vocabulary -/

/-- GPRs that Stage 1A leaves untouched and later code relies on:
    `x0`, `x1`, `x2`, `x18`, `x19`, `x20`, `x24..x30`. -/
def keptGprs : List Reg :=
  [.x0, .x1, .x2, .x18, .x19, .x20, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers that Stage 1A leaves untouched: `v8..v15` and `v24..v31`. -/
def keptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- Frame of Stage 1A: `sp`, `keptGprs` and `keptVregs` are unchanged, stated with the shared
    `Stage1Frame.GprsEq` / `Stage1Frame.VregsEq`. -/
def Stage1AFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq keptGprs s sf ∧ VregsEq keptVregs s sf

theorem Stage1AFrame.refl (s : State) : Stage1AFrame s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Stage1AFrame.trans {s t u : State} (h1 : Stage1AFrame s t) (h2 : Stage1AFrame t u) :
    Stage1AFrame s u :=
  ⟨h2.1.trans h1.1, fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun i hi => (h2.2.2 i hi).trans (h1.2.2 i hi)⟩

/-- The loop constants live in registers that Stage 1A does not touch. -/
theorem loopConsts_of_frame {lutBase : BitVec 64} {s sf : State} (hc : LoopConsts lutBase s)
    (h : Stage1AFrame s sf) : LoopConsts lutBase sf where
  v8  := (h.2.2 8#5 (by decide)).trans hc.v8
  v9  := (h.2.2 9#5 (by decide)).trans hc.v9
  v10 := (h.2.2 10#5 (by decide)).trans hc.v10
  v11 := (h.2.2 11#5 (by decide)).trans hc.v11
  v24 := (h.2.2 24#5 (by decide)).trans hc.v24
  v25 := (h.2.2 25#5 (by decide)).trans hc.v25
  v26 := (h.2.2 26#5 (by decide)).trans hc.v26
  v27 := (h.2.2 27#5 (by decide)).trans hc.v27
  v28 := (h.2.2 28#5 (by decide)).trans hc.v28
  v29 := (h.2.2 29#5 (by decide)).trans hc.v29
  v30 := (h.2.2 30#5 (by decide)).trans hc.v30
  v31 := (h.2.2 31#5 (by decide)).trans hc.v31
  x25 := (h.2.1 (.gpr 25#5) (by simp [keptGprs])).trans hc.x25
  x29 := (h.2.1 (.gpr 29#5) (by simp [keptGprs])).trans hc.x29
  x28 := (h.2.1 (.gpr 28#5) (by simp [keptGprs])).trans hc.x28
  x27 := (h.2.1 (.gpr 27#5) (by simp [keptGprs])).trans hc.x27
  x30 := (h.2.1 (.gpr 30#5) (by simp [keptGprs])).trans hc.x30
  x20 := (h.2.1 (.gpr 20#5) (by simp [keptGprs])).trans hc.x20

/-! ## Part 4: symbolic execution -/

/-- Closes `base + k#64 + 4#64 = base + k'#64` for literal offsets. -/
local macro "pc4" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

section Steps

variable {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
  {post : State → SepProp → Prop} {pc pc' : BitVec 64}

private theorem h_tbl16 {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdTbl true rm 0#2 false rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (tbl16 a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_tbl16 hpc hrun hfetch rfl hnext

private theorem h_and16 {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (a &&& b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_and16 hpc hrun hfetch rfl hnext

private theorem h_cmtst16 {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b10001#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (cmtst16 a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_cmtst16 hpc hrun hfetch rfl hnext

private theorem h_addp16 {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b10111#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (addp16 a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_addp16 hpc hrun hfetch rfl hnext

private theorem h_pmull1q {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdPmull false true rm rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (evalPmull false true a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_pmull1q hpc hrun hfetch rfl hnext

private theorem h_fmovXD {rn rd : BitVec 5} (r : Reg) {a : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : Reg.fromZRBits rd = r) (hn : s.readVReg128 rn = a) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r (lane64 a 0)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hn hpc'; exact step_fmovXD hpc hrun hfetch rfl hnext

private theorem h_umovD1 {rn rd : BitVec 5} (r : Reg) {a : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b11000#5 0b0111#4 rn rd))
    (hr : Reg.fromZRBits rd = r) (hn : s.readVReg128 rn = a) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r (lane64 a 1)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hn hpc'; exact step_umovD1 hpc hrun hfetch rfl hnext

private theorem h_fmovDX {rn rd : BitVec 5} (r : Reg) {x : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 7#3 rn rd))
    (hr : Reg.fromZRBits rn = r) (hx : s.readReg64 r = x) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (x.zeroExtend 128)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hx hpc'; exact step_fmovDX hpc hrun hfetch rfl hnext

end Steps

local macro "nstep2" r:ident h:term:max pc:term:max : tactic =>
  `(tactic| refine $r (pc' := $pc) (by wp_norm_lhs) (by wp_norm_lhs) $h (by wp_norm_lhs)
      (by wp_norm_lhs) (by pc4) ?_)

local macro "nstepR" r:ident reg:term:max h:term:max pc:term:max : tactic =>
  `(tactic| refine $r $reg (pc' := $pc) (by wp_norm_lhs) (by wp_norm_lhs) $h rfl (by wp_norm_lhs)
      (by pc4) ?_)

/-- The NEON half (`stage1a_after_nibbles` → the unlabelled midpoint after the last `fmov`):
    classification, the three `cmtst`s, the
    `addp` movemask trees and the three moves to `x6` / `x14` / `x15`. -/
private theorem stage1a_neon (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x19c#64) (hrun : s.status = .Running)
    (hv24 : s.readVReg128 24#5 = bitMaskVec)
    (hv26 : s.readVReg128 26#5 = lowTblVec) (hv27 : s.readVReg128 27#5 = highTblVec)
    (hv28 : s.readVReg128 28#5 = splat8 0x1f#8) (hv29 : s.readVReg128 29#5 = splat8 0x5c#8)
    (hv30 : s.readVReg128 30#5 = splat8 0x60#8) :
    SepWP (stage1WordsProgram base) (base + 0x264#64) s P
      (sepPost (fun sf =>
        sf.readReg64 .x6 = lane64 (mask01Vec
          (clsVec (s.readVReg128 0#5) (s.readVReg128 4#5))
          (clsVec (s.readVReg128 1#5) (s.readVReg128 5#5))
          (clsVec (s.readVReg128 2#5) (s.readVReg128 6#5))
          (clsVec (s.readVReg128 3#5) (s.readVReg128 7#5))) 0 ∧
        sf.readReg64 .x14 = lane64 (mask01Vec
          (clsVec (s.readVReg128 0#5) (s.readVReg128 4#5))
          (clsVec (s.readVReg128 1#5) (s.readVReg128 5#5))
          (clsVec (s.readVReg128 2#5) (s.readVReg128 6#5))
          (clsVec (s.readVReg128 3#5) (s.readVReg128 7#5))) 1 ∧
        sf.readReg64 .x15 = lane64 (mask2Vec
          (clsVec (s.readVReg128 0#5) (s.readVReg128 4#5))
          (clsVec (s.readVReg128 1#5) (s.readVReg128 5#5))
          (clsVec (s.readVReg128 2#5) (s.readVReg128 6#5))
          (clsVec (s.readVReg128 3#5) (s.readVReg128 7#5))) 0 ∧
        sf.readReg64 .x21 = s.readReg64 .x21 ∧ sf.readReg64 .x22 = s.readReg64 .x22 ∧
        sf.readReg64 .x23 = s.readReg64 .x23 ∧ Stage1AFrame s sf) P) := by
  simp only [Stage1AFrame, GprsEq, VregsEq, keptGprs, keptVregs, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true, mask01Vec, mask2Vec, clsVec,
    ← hv24, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30]
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x19c) (base + 0x1a0#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1a0) (base + 0x1a4#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1a4) (base + 0x1a8#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1a8) (base + 0x1ac#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1ac) (base + 0x1b0#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1b0) (base + 0x1b4#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1b4) (base + 0x1b8#64)
  nstep2 h_tbl16 (stage1_fetch base stage1_decode_0x1b8) (base + 0x1bc#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x1bc) (base + 0x1c0#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x1c0) (base + 0x1c4#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x1c4) (base + 0x1c8#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x1c8) (base + 0x1cc#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1cc) (base + 0x1d0#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1d0) (base + 0x1d4#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1d4) (base + 0x1d8#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1d8) (base + 0x1dc#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1dc) (base + 0x1e0#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1e0) (base + 0x1e4#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1e4) (base + 0x1e8#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1e8) (base + 0x1ec#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1ec) (base + 0x1f0#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1f0) (base + 0x1f4#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1f4) (base + 0x1f8#64)
  nstep2 h_cmtst16 (stage1_fetch base stage1_decode_0x1f8) (base + 0x1fc#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x1fc) (base + 0x200#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x200) (base + 0x204#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x204) (base + 0x208#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x208) (base + 0x20c#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x20c) (base + 0x210#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x210) (base + 0x214#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x214) (base + 0x218#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x218) (base + 0x21c#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x21c) (base + 0x220#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x220) (base + 0x224#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x224) (base + 0x228#64)
  nstep2 h_and16 (stage1_fetch base stage1_decode_0x228) (base + 0x22c#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x22c) (base + 0x230#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x230) (base + 0x234#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x234) (base + 0x238#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x238) (base + 0x23c#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x23c) (base + 0x240#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x240) (base + 0x244#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x244) (base + 0x248#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x248) (base + 0x24c#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x24c) (base + 0x250#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x250) (base + 0x254#64)
  nstep2 h_addp16 (stage1_fetch base stage1_decode_0x254) (base + 0x258#64)
  nstepR h_fmovXD (.gpr 6#5) (stage1_fetch base stage1_decode_0x258) (base + 0x25c#64)
  nstepR h_umovD1 (.gpr 14#5) (stage1_fetch base stage1_decode_0x25c) (base + 0x260#64)
  nstepR h_fmovXD (.gpr 15#5) (stage1_fetch base stage1_decode_0x260) (base + 0x264#64)
  wp_done

private theorem evalLogical_bic (x y : BitVec 64) (ps : PState) :
    (evalLogical .W64 .BIC x y ps).fst = x &&& ~~~y := rfl

private theorem pmull_prefixXor (x : BitVec 64) :
    lane64 (polyMul 64 x 0xffffffffffffffff#64) 0 = prefixXor x := by
  rw [lane64_zero]; exact polyMul_allOnes_eq_prefixXor x

/-- `stage1BlockMath` with the three class bitmasks abstracted. -/
def blockCore (m0 m1 m2 : BitVec 64) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  let sep  := m0
  let op   := m0 &&& m1
  let bs   := m2 &&& m1
  let rawQ := m2 &&& ~~~m1
  let (escaped, nextEsc) := findEscaped bs st0.escaped
  let realQ := rawQ &&& ~~~escaped
  let (inStr, nextInStr) := computeInString realQ st0.inString
  let scalars := ~~~(inStr ||| realQ ||| sep)
  let ps : BitVec 64 := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalars &&& ~~~((scalars <<< 1) ||| ps)
  let nextPrevScalar := scalars.getLsbD 63
  let structurals := (op &&& ~~~inStr) ||| (realQ &&& inStr) ||| scalarStarts
  (structurals, { inString := nextInStr, escaped := nextEsc, prevWasScalar := nextPrevScalar })

theorem stage1BlockMath_eq_blockCore (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    stage1BlockMath bytes st0 =
      blockCore (packBits64 (fun i => clsM0 (bytes i).toBitVec))
        (packBits64 (fun i => clsM1 (bytes i).toBitVec))
        (packBits64 (fun i => clsM2 (bytes i).toBitVec)) st0 := rfl

/-- The scalar half (the unlabelled midpoint → `stage1b`): escape carry-chain, `pmull` prefix-XOR
    and structural mask. -/
private theorem stage1a_scalar (base : BitVec 64) (s : State) (P : SepProp)
    (m0 m1 m2 : BitVec 64) (st : Stage1State)
    (hpc : s.pc = base + 0x264#64) (hrun : s.status = .Running)
    (hx6 : s.readReg64 .x6 = m0) (hx14 : s.readReg64 .x14 = m1) (hx15 : s.readReg64 .x15 = m2)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hv31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128) :
    SepWP (stage1WordsProgram base) (base + 0x2dc#64) s P
      (sepPost (fun sf =>
        sf.readReg64 .x10 = (blockCore m0 m1 m2 st).1 ∧
        sf.readReg64 .x21 = encEsc (blockCore m0 m1 m2 st).2.escaped ∧
        sf.readReg64 .x22 = encInStr (blockCore m0 m1 m2 st).2.inString ∧
        sf.readReg64 .x23 = encScalar (blockCore m0 m1 m2 st).2.prevWasScalar ∧
        Stage1AFrame s sf) P) := by
  have hf264 := stage1_fetch base stage1_decode_0x264
  have hf268 := stage1_fetch base stage1_decode_0x268
  have hf26c := stage1_fetch base stage1_decode_0x26c
  have hf270 := stage1_fetch base stage1_decode_0x270
  have hf274 := stage1_fetch base stage1_decode_0x274
  have hf278 := stage1_fetch base stage1_decode_0x278
  have hf27c := stage1_fetch base stage1_decode_0x27c
  have hf280 := stage1_fetch base stage1_decode_0x280
  have hf284 := stage1_fetch base stage1_decode_0x284
  have hf288 := stage1_fetch base stage1_decode_0x288
  have hf28c := stage1_fetch base stage1_decode_0x28c
  have hf290 := stage1_fetch base stage1_decode_0x290
  have hf294 := stage1_fetch base stage1_decode_0x294
  have hf298 := stage1_fetch base stage1_decode_0x298
  have hf29c := stage1_fetch base stage1_decode_0x29c
  have hfa := stage1_fetch base stage1_decode_0x2a0
  have hfb := stage1_fetch base stage1_decode_0x2a4
  have hfc := stage1_fetch base stage1_decode_0x2a8
  have hf2ac := stage1_fetch base stage1_decode_0x2ac
  have hf2b0 := stage1_fetch base stage1_decode_0x2b0
  have hf2b4 := stage1_fetch base stage1_decode_0x2b4
  have hf2b8 := stage1_fetch base stage1_decode_0x2b8
  have hf2bc := stage1_fetch base stage1_decode_0x2bc
  have hf2c0 := stage1_fetch base stage1_decode_0x2c0
  have hf2c4 := stage1_fetch base stage1_decode_0x2c4
  have hf2c8 := stage1_fetch base stage1_decode_0x2c8
  have hf2cc := stage1_fetch base stage1_decode_0x2cc
  have hf2d0 := stage1_fetch base stage1_decode_0x2d0
  have hf2d4 := stage1_fetch base stage1_decode_0x2d4
  have hf2d8 := stage1_fetch base stage1_decode_0x2d8
  generalize stage1WordsProgram base = prog at *
  simp only [Stage1AFrame, GprsEq, VregsEq, keptGprs, keptVregs, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  refine h_fmovDX (.gpr 3#5) (pc' := base + 0x2a4#64) (by wp_norm_lhs) (by wp_norm_lhs) hfa rfl
    (by wp_norm_lhs) (by pc4) ?_
  refine h_pmull1q (pc' := base + 0x2a8#64) (by wp_norm_lhs) (by wp_norm_lhs) hfb
    (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine h_fmovXD (.gpr 7#5) (pc' := base + 0x2ac#64) (by wp_norm_lhs) (by wp_norm_lhs) hfc rfl
    (by wp_norm_lhs) (by pc4) ?_
  rw [pmull_prefixXor]
  sym_block
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?_, ?_, ?_, ?_, ?_⟩, Entails.refl _⟩
  all_goals try refine Eq.trans (b := ?_) (by wp_norm_lhs) ?_
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr, encScalar]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr, encScalar]
    bv_decide
  · repeat' apply And.intro
    all_goals wp_norm_goal

/-! ## Part 5: the Stage 1A block specification -/

/-- Postcondition of Stage 1A at `base + Stage1Labels.stage1b`, relating the final state `sf` to the initial
    state `s`: `x10` is the structural mask of the block, `x21` / `x22` / `x23` carry the next
    scanner state, the loop constants are intact and the frame registers are unchanged. -/
structure Stage1APost (lutBase : BitVec 64) (bytes : Fin 64 → UInt8) (st : Stage1State)
    (s sf : State) : Prop where
  mask : sf.readReg64 .x10 = (stage1BlockStep bytes st).1
  escaped : sf.readReg64 .x21 = encEsc (stage1BlockStep bytes st).2.escaped
  inString : sf.readReg64 .x22 = encInStr (stage1BlockStep bytes st).2.inString
  prevWasScalar : sf.readReg64 .x23 = encScalar (stage1BlockStep bytes st).2.prevWasScalar
  consts : LoopConsts lutBase sf
  frame : Stage1AFrame s sf

/-- **Stage 1A** (`.Lstage1a_after_nibbles` → `.Lstage1b`).

    Given the high / low nibbles of the 64-byte block `bytes` in `v0..v3` / `v4..v7`, the loop
    constants, and the scanner state `st` carried in `x21` / `x22` / `x23`, the machine code
    computes exactly `stage1BlockStep bytes st`: the structural mask in `x10` and the next
    scanner state in `x21` / `x22` / `x23`. No memory is touched (`P` is an arbitrary frame). -/
theorem stage1a_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bytes : Fin 64 → UInt8) (st : Stage1State)
    (hpc : s.pc = base + Stage1Labels.stage1a_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : LoopConsts lutBase s)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.stage1b) s P
      (sepPost (Stage1APost lutBase bytes st s) P) := by
  change s.pc = base + 0x19c#64 at hpc
  show SepWP _ (base + 0x2dc#64) _ _ _
  refine SepWP.seq
    (stage1a_neon base s P hpc hrun hc.v24 hc.v26 hc.v27 hc.v28 hc.v29 hc.v30) ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨h6, h14, h15, h21, h22, h23, hfr⟩, hent⟩ := hmid
  obtain ⟨hm0, hm1, hm2⟩ := masks_eq bytes _ _ _ _ _ _ _ _ hnib
  have hv31 := (hfr.2.2 31#5 (by decide)).trans hc.v31
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (stage1a_scalar base sm P _ _ _ st hpcm hrunm (h6.trans hm0)
    (h14.trans hm1) (h15.trans hm2) (h21.trans hx21) (h22.trans hx22) (h23.trans hx23) hv31) ?_
  intro sf Pf _ _ hfin
  obtain ⟨⟨g10, g21, g22, g23, gfr⟩, gent⟩ := hfin
  rw [← stage1BlockMath_eq_blockCore, stage1BlockMath_eq_stage1BlockStep] at g10 g21 g22 g23
  exact ⟨⟨g10, g21, g22, g23, loopConsts_of_frame hc (hfr.trans gfr), hfr.trans gfr⟩, gent⟩

/-- Continuation-passing form of `stage1a_spec`, for use as one step of a larger `SepWP`
    chain. -/
theorem stage1a_spec_cps (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bytes : Fin 64 → UInt8) (st : Stage1State) {tgt : BitVec 64}
    {post : State → SepProp → Prop}
    (hpc : s.pc = base + Stage1Labels.stage1a_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : LoopConsts lutBase s)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hnext : ∀ sf : State, sf.pc = base + Stage1Labels.stage1b → sf.status = .Running →
      Stage1APost lutBase bytes st s sf → SepWP (stage1WordsProgram base) tgt sf P post) :
    SepWP (stage1WordsProgram base) tgt s P post := by
  refine SepWP.seq (stage1a_spec base lutBase s P bytes st hpc hrun hnib hc hx21 hx22 hx23) ?_
  intro sf Pf hpcf hrunf hfin
  exact SepWP.weaken_pre hfin.2 (hnext sf hpcf hrunf hfin.1)

end SimdJson.Proofs.Stage1AAsm
