import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Stage1Bytes
import SimdJson.Proofs.Stage1Ring

/-!
# Setup, Block Load, Loop Back-Edges and Drain-Loop Control of `_simdjson_stage1_lut`

Glue blocks of the 3-mode ring-buffered kernel, stated over `stage1WordsProgram base`:

* **1** `stage1_setup_spec` (`0x7c` .. `0x18c`): NEON / scalar constant construction and the loop-entry
  test `cmp x0, x1; b.hs .Ltail_check_nobs` (plus 3 `nop`s of alignment padding before `.Lmain_loop`).
* **2** `load_block_chunks_spec` / `load_block_spec`: `ldp q0, q1, [x0], #32; ldp q2, q3, [x0], #32` at each of
  the three loop heads.
* **3** `nobs_flatten_done_spec`, `bs_flatten_done_spec`, `utf8_nobs_done_spec`: per-mode loop tails.
* **4** `drain_ring_entry_spec`, `drain_loop_head_spec`, `drain_loop_tail_spec`: drain-loop control.
-/

namespace SimdJson.Proofs.SetupLoopAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.TailCopyAsm (bytesAt blockChunk pack128 bytesAt_64_eq lane8_blockChunk)
open SimdJson.Proofs.Stage1Ring (ringMem ringRest ringMem_focus)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x98 → 0x1a4, 0x3cc → 0x3d8, 0x5e0 → 0x5e4,
  0x8ec → 0x900, 0x940 → 0x970, 0xbe0 → 0xbe4, 0xe80 → 0xe98, 0xed8 → 0xef4,
  0x1174 → 0x1180, 0x12b8 → 0x12c8]

/-! ## Register-frame vocabulary -/

/-- Every GPR `x0..x30`. -/
def allGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs the setup block does not write: all of `x0..x30` except `x9`, `x10`. -/
def setupGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs the block load does not write: `x1..x30`. -/
def loadGprs : List Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs `.Lbs_flatten_done` (stay path) does not write: all except `x13`. -/
def bsDoneGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs `.Lbs_flatten_done` → `.Lbs_to_mode0` does not write: all except `x13`, `x19`. -/
def bsToMode0Gprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs `.Lutf8_nobs_done` (stay path) does not write: all except `x13`, `x26`. -/
def utf8DoneGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28, .x29, .x30]

/-- The GPRs `.Lutf8_nobs_done` → `.Lutf8_to_mode0` does not write: all except `x9`, `x12`, `x13`, `x19`, `x24`, `x26`. -/
def utf8ToMode0Gprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x10, .x11, .x14, .x15, .x16, .x17, .x18, .x20, .x21, .x22, .x23, .x25, .x27, .x28, .x29, .x30]

/-- The GPRs `.Ldrain_ring` and the drain-loop tail do not write: all except `x14`. -/
def drainGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs the drain-loop head does not write: all except `x10`, `x16`. -/
def drainHeadGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x11, .x12, .x13, .x14, .x15, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- All SIMD registers `v0..v31`. -/
def allVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- The SIMD registers the setup block does not write: `v0..v7`, `v16..v23`. -/
def setupVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5]

/-- The SIMD registers the block load does not write: `v4..v31`. -/
def loadVregs : List (BitVec 5) := [4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- The SIMD registers `.Lnobs_flatten_done` / `.Lbs_flatten_done` (stay) do not write: all except `v14`, `v15`. -/
def idxKeepVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- The SIMD registers `.Lbs_flatten_done` → `.Lbs_to_mode0` does not write: all except `v11`, `v14`, `v15`, `v29`, `v30`. -/
def bsToMode0Vregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 12#5, 13#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 31#5]

/-- The SIMD registers `.Lutf8_nobs_done` → `.Lutf8_to_mode0` does not write: all except `v14`, `v15`, `v30`. -/
def utf8ToMode0Vregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 31#5]

/-- The SIMD registers the drain-loop tail does not write: all except `v14`, `v15`, `v16`. -/
def drainTailVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

private def vregsA : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]
private def vregsB : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 26#5, 27#5]
private def vregsC : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 28#5, 29#5, 30#5, 31#5]

/-- Frame of the setup block: `sp`, every GPR except `x9`/`x10`, and `v0..v7`, `v16..v23` are
    unchanged. (Flags are written by the final `cmp`.) -/
def SetupFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq setupVregs s sf

/-- Frame of the block load: `sp`, flags, `x1..x30` and `v4..v31` are unchanged. -/
def LoadFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ sf.pstate = s.pstate ∧ GprsEq loadGprs s sf ∧ VregsEq loadVregs s sf

private theorem gkeep {L : List Reg} {s t : State} (h : GprsEq L s t) (r : Reg)
    (hr : r ∈ L := by simp [allGprs, setupGprs, loadGprs, bsDoneGprs, bsToMode0Gprs,
      utf8DoneGprs, utf8ToMode0Gprs, drainGprs, drainHeadGprs]) :
    t.readReg64 r = s.readReg64 r := h r hr

private theorem vkeep {L : List (BitVec 5)} {s t : State} (h : VregsEq L s t) (i : BitVec 5)
    (hi : i ∈ L := by decide) : t.readVReg128 i = s.readVReg128 i := h i hi

private theorem gprsEq_trans {L : List Reg} {s t u : State} (h1 : GprsEq L s t)
    (h2 : GprsEq L t u) : GprsEq L s u := fun r hr => (h2 r hr).trans (h1 r hr)

private theorem vregsEq_trans {L : List (BitVec 5)} {s t u : State} (h1 : VregsEq L s t)
    (h2 : VregsEq L t u) : VregsEq L s u := fun i hi => (h2 i hi).trans (h1 i hi)

private theorem vregsEq_sub {L L' : List (BitVec 5)} {s t : State} (h : VregsEq L s t)
    (hsub : ∀ i ∈ L', i ∈ L := by decide) : VregsEq L' s t := fun i hi => h i (hsub i hi)

private theorem gprsEq_sub {L L' : List Reg} {s t : State} (h : GprsEq L s t)
    (hsub : ∀ r ∈ L', r ∈ L) : GprsEq L' s t := fun r hr => h r (hsub r hr)

/-! ## 1. Constant setup (`base + 0x98#64` .. `base + 0x19c#64`) -/

/-- `base + 0x98#64` .. `base + 0x10c#64`: build `v8`, `v9`, `v10`. -/
private theorem setup_blk1 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x98#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x110#64) s P
      (sepPost (fun sf => sf.readVReg128 8#5 = utf8Tbl1HiVec ∧
          sf.readVReg128 9#5 = utf8Tbl1LoVec ∧ sf.readVReg128 10#5 = utf8Tbl2HiVec ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregsA s sf) P) := by
  have hf98 := stage1_fetch base stage1_decode_0x98
  have hf9c := stage1_fetch base stage1_decode_0x9c
  have hfa0 := stage1_fetch base stage1_decode_0xa0
  have hfa4 := stage1_fetch base stage1_decode_0xa4
  have hfa8 := stage1_fetch base stage1_decode_0xa8
  have hfac := stage1_fetch base stage1_decode_0xac
  have hfb0 := stage1_fetch base stage1_decode_0xb0
  have hfb4 := stage1_fetch base stage1_decode_0xb4
  have hfb8 := stage1_fetch base stage1_decode_0xb8
  have hfbc := stage1_fetch base stage1_decode_0xbc
  have hfc0 := stage1_fetch base stage1_decode_0xc0
  have hfc4 := stage1_fetch base stage1_decode_0xc4
  have hfc8 := stage1_fetch base stage1_decode_0xc8
  have hfcc := stage1_fetch base stage1_decode_0xcc
  have hfd0 := stage1_fetch base stage1_decode_0xd0
  have hfd4 := stage1_fetch base stage1_decode_0xd4
  have hfd8 := stage1_fetch base stage1_decode_0xd8
  have hfdc := stage1_fetch base stage1_decode_0xdc
  have hfe0 := stage1_fetch base stage1_decode_0xe0
  have hfe4 := stage1_fetch base stage1_decode_0xe4
  have hfe8 := stage1_fetch base stage1_decode_0xe8
  have hfec := stage1_fetch base stage1_decode_0xec
  have hff0 := stage1_fetch base stage1_decode_0xf0
  have hff4 := stage1_fetch base stage1_decode_0xf4
  have hff8 := stage1_fetch base stage1_decode_0xf8
  have hffc := stage1_fetch base stage1_decode_0xfc
  have hf100 := stage1_fetch base stage1_decode_0x100
  have hf104 := stage1_fetch base stage1_decode_0x104
  have hf108 := stage1_fetch base stage1_decode_0x108
  have hf10c := stage1_fetch base stage1_decode_0x10c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregsA, utf8Tbl1HiVec, utf8Tbl1LoVec, utf8Tbl2HiVec,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  wp_done

/-- `base + 0x110#64` .. `base + 0x150#64`: build `v11..v15`, `v24`, `v25`, `v28..v31`. -/
private theorem setup_blk2 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x110#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x154#64) s P
      (sepPost (fun sf => sf.readVReg128 11#5 = splat8 0x0d#8 ∧
          sf.readVReg128 12#5 = 0#128 ∧ sf.readVReg128 13#5 = 0#128 ∧
          sf.readVReg128 14#5 = splat32 0xffffff00#32 ∧
          sf.readVReg128 15#5 = splat32 0xffffff20#32 ∧
          sf.readVReg128 24#5 = bitMaskVec ∧ sf.readVReg128 25#5 = splat8 0x0f#8 ∧
          sf.readVReg128 28#5 = splat8 0x1f#8 ∧ sf.readVReg128 29#5 = splat8 0x3c#8 ∧
          sf.readVReg128 30#5 = splat32 64#32 ∧
          sf.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128 ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregsB s sf) P) := by
  have hf110 := stage1_fetch base stage1_decode_0x110
  have hf114 := stage1_fetch base stage1_decode_0x114
  have hf118 := stage1_fetch base stage1_decode_0x118
  have hf11c := stage1_fetch base stage1_decode_0x11c
  have hf120 := stage1_fetch base stage1_decode_0x120
  have hf124 := stage1_fetch base stage1_decode_0x124
  have hf128 := stage1_fetch base stage1_decode_0x128
  have hf12c := stage1_fetch base stage1_decode_0x12c
  have hf130 := stage1_fetch base stage1_decode_0x130
  have hf134 := stage1_fetch base stage1_decode_0x134
  have hf138 := stage1_fetch base stage1_decode_0x138
  have hf13c := stage1_fetch base stage1_decode_0x13c
  have hf140 := stage1_fetch base stage1_decode_0x140
  have hf144 := stage1_fetch base stage1_decode_0x144
  have hf148 := stage1_fetch base stage1_decode_0x148
  have hf14c := stage1_fetch base stage1_decode_0x14c
  have hf150 := stage1_fetch base stage1_decode_0x150
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregsB, bitMaskVec, splat8, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_done

/-- `base + 0x154#64` .. `base + 0x194#64`: build `v26`, `v27`. -/
private theorem setup_blk3 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x154#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x198#64) s P
      (sepPost (fun sf => sf.readVReg128 26#5 = lowTblVecNobs ∧
          sf.readVReg128 27#5 = highTblVecNobs ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregsC s sf) P) := by
  have hf154 := stage1_fetch base stage1_decode_0x154
  have hf158 := stage1_fetch base stage1_decode_0x158
  have hf15c := stage1_fetch base stage1_decode_0x15c
  have hf160 := stage1_fetch base stage1_decode_0x160
  have hf164 := stage1_fetch base stage1_decode_0x164
  have hf168 := stage1_fetch base stage1_decode_0x168
  have hf16c := stage1_fetch base stage1_decode_0x16c
  have hf170 := stage1_fetch base stage1_decode_0x170
  have hf174 := stage1_fetch base stage1_decode_0x174
  have hf178 := stage1_fetch base stage1_decode_0x178
  have hf17c := stage1_fetch base stage1_decode_0x17c
  have hf180 := stage1_fetch base stage1_decode_0x180
  have hf184 := stage1_fetch base stage1_decode_0x184
  have hf188 := stage1_fetch base stage1_decode_0x188
  have hf18c := stage1_fetch base stage1_decode_0x18c
  have hf190 := stage1_fetch base stage1_decode_0x190
  have hf194 := stage1_fetch base stage1_decode_0x194
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregsC, lowTblVecNobs, highTblVecNobs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  wp_done

/-- `base + 0x198#64` .. `base + 0x19c#64`, loop entered: `cmp x0, x1; b.hs .Ltail_check_nobs` falls
    through into `.Lmain_loop`. -/
private theorem setup_test_loop (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x198#64) (hrun : s.status = .Running)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + 0x1a0#64) s P
      (sepPost (fun sf => sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq allVregs s sf) P) := by
  have hf198 := stage1_fetch base stage1_decode_0x198
  have hf19c := stage1_fetch base stage1_decode_0x19c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have hcs : (s.readReg64 .x1).ule (s.readReg64 .x0) = false := by
    revert hlt; generalize s.readReg64 .x0 = a; generalize s.readReg64 .x1 = b; intro h; bv_decide
  sym_block
  wp_done

/-- `base + 0x198#64` .. `base + 0x19c#64`, no full block: `cmp x0, x1; b.hs .Ltail_check_nobs` is taken. -/
private theorem setup_test_exit (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x198#64) (hrun : s.status = .Running)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + 0x3dc#64) s P
      (sepPost (fun sf => sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq allVregs s sf) P) := by
  have hf198 := stage1_fetch base stage1_decode_0x198
  have hf19c := stage1_fetch base stage1_decode_0x19c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have hcs : (s.readReg64 .x1).ule (s.readReg64 .x0) = true := by
    revert hge; generalize s.readReg64 .x0 = a; generalize s.readReg64 .x1 = b; intro h; bv_decide
  sym_block
  wp_done

/-- Postcondition of the setup block. -/
def SetupPost (lutBase : BitVec 64) (s sf : State) : Prop :=
  CommonConsts lutBase sf ∧
  sf.readVReg128 11#5 = splat8 0x0d#8 ∧
  sf.readVReg128 12#5 = 0#128 ∧ sf.readVReg128 13#5 = 0#128 ∧
  sf.readVReg128 14#5 = splat32 (baseIdxOf 0) ∧
  sf.readVReg128 15#5 = splat32 (baseIdxOf 0 + 32#32) ∧
  sf.readVReg128 29#5 = splat8 0x3c#8 ∧ sf.readVReg128 30#5 = splat32 64#32 ∧
  SetupFrame s sf

private theorem baseIdx0_eq : baseIdxOf 0 = 0xffffff00#32 := by decide
private theorem baseIdx0_32_eq : baseIdxOf 0 + 32#32 = 0xffffff20#32 := by decide

/-- `base + 0x98#64` .. `base + 0x194#64`: the whole constant construction, up to the loop-entry test. -/
private theorem setup_consts (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + 0x98#64) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base) (base + 0x198#64) s P
      (sepPost (SetupPost lutBase s) P) := by
  refine SepWP.seq (setup_blk1 base s P hpc hrun) ?_
  intro s1 P1 hpc1 hrun1 ⟨⟨a8, a9, a10, asp, ag, av⟩, hent1⟩
  refine SepWP.weaken_pre hent1 ?_
  refine SepWP.seq (setup_blk2 base s1 P hpc1 hrun1) ?_
  intro s2 P2 hpc2 hrun2
    ⟨⟨b11, b12, b13, b14, b15, b24, b25, b28, b29, b30, b31, bsp, bg, bv⟩, hent2⟩
  refine SepWP.weaken_pre hent2 ?_
  refine SepWP.mono (setup_blk3 base s2 P hpc2 hrun2) ?_
  intro s3 P3 _ _ ⟨⟨c26, c27, csp, cg, cv⟩, hent3⟩
  have g := gprsEq_trans (gprsEq_trans ag bg) cg
  refine ⟨⟨CommonConsts.mk ?_ ?_ ?_ ?_ ?_ c26 c27 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, csp.trans (bsp.trans asp), g,
    vregsEq_trans (vregsEq_trans (vregsEq_sub av) (vregsEq_sub bv)) (vregsEq_sub cv)⟩, hent3⟩
  · exact (vkeep cv 8#5).trans ((vkeep bv 8#5).trans a8)
  · exact (vkeep cv 9#5).trans ((vkeep bv 9#5).trans a9)
  · exact (vkeep cv 10#5).trans ((vkeep bv 10#5).trans a10)
  · exact (vkeep cv 24#5).trans b24
  · exact (vkeep cv 25#5).trans b25
  · exact (vkeep cv 28#5).trans b28
  · exact (vkeep cv 31#5).trans b31
  · exact (gkeep g .x25).trans hx25
  · exact (gkeep g .x29).trans hx29
  · exact (gkeep g .x28).trans hx28
  · exact (gkeep g .x27).trans hx27
  · exact (gkeep g .x30).trans hx30
  · exact (gkeep g .x20).trans hx20
  · exact (vkeep cv 11#5).trans b11
  · exact (vkeep cv 12#5).trans b12
  · exact (vkeep cv 13#5).trans b13
  · rw [baseIdx0_eq]; exact (vkeep cv 14#5).trans b14
  · rw [baseIdx0_32_eq]; exact (vkeep cv 15#5).trans b15
  · exact (vkeep cv 29#5).trans b29
  · exact (vkeep cv 30#5).trans b30

private theorem setupPost_of_test {lutBase : BitVec 64} {s t u : State}
    (h : SetupPost lutBase s t) (hsp : u.sp = t.sp) (hg : GprsEq allGprs t u)
    (hv : VregsEq allVregs t u) : SetupPost lutBase s u := by
  obtain ⟨hc, h11, h12, h13, h14, h15, h29, h30, fsp, fg, fv⟩ := h
  exact ⟨hc.of_frame (gprsEq_sub hg (by simp [commonConstGprs, allGprs])) (vregsEq_sub hv),
    (vkeep hv 11#5).trans h11, (vkeep hv 12#5).trans h12, (vkeep hv 13#5).trans h13,
    (vkeep hv 14#5).trans h14, (vkeep hv 15#5).trans h15, (vkeep hv 29#5).trans h29,
    (vkeep hv 30#5).trans h30, hsp.trans fsp,
    gprsEq_trans fg (gprsEq_sub hg (by simp [allGprs, setupGprs])),
    vregsEq_trans fv (vregsEq_sub hv)⟩

/-- **Setup, loop entered** (`base + 0x98#64` → `base + Stage1Labels.main_loop`, `x0 <u x1`). -/
theorem stage1_setup_loop_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + 0x98#64) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s P
      (sepPost (SetupPost lutBase s) P) := by
  refine SepWP.seq (setup_consts base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29) ?_
  intro sm Pm hpcm hrunm ⟨hm, hent⟩
  refine SepWP.weaken_pre hent ?_
  have g := hm.2.2.2.2.2.2.2.2.2.1
  rw [← gkeep g .x0, ← gkeep g .x1] at hlt
  refine SepWP.mono (setup_test_loop base sm P hpcm hrunm hlt) ?_
  intro sf Pf _ _ ⟨⟨fsp, fg, fv⟩, hentf⟩
  exact ⟨setupPost_of_test hm fsp fg fv, hentf⟩

/-- **Setup, no full block** (`base + 0x98#64` → `base + Stage1Labels.tail_check_nobs`, `¬ x0 <u x1`). -/
theorem stage1_setup_exit_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + 0x98#64) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_nobs) s P
      (sepPost (SetupPost lutBase s) P) := by
  refine SepWP.seq (setup_consts base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29) ?_
  intro sm Pm hpcm hrunm ⟨hm, hent⟩
  refine SepWP.weaken_pre hent ?_
  have g := hm.2.2.2.2.2.2.2.2.2.1
  rw [← gkeep g .x0, ← gkeep g .x1] at hge
  refine SepWP.mono (setup_test_exit base sm P hpcm hrunm hge) ?_
  intro sf Pf _ _ ⟨⟨fsp, fg, fv⟩, hentf⟩
  exact ⟨setupPost_of_test hm fsp fg fv, hentf⟩

/-- **1. Constant setup** (`base + 0x98#64` → `base + Stage1Labels.main_loop` if `x0 <u x1`, else
    `base + Stage1Labels.tail_check_nobs`): the `movz/movk/fmov/ins/movi/dup` constant construction
    and `cmp x0, x1; b.hs .Ltail_check_nobs`. Establishes `CommonConsts`,
    `v11 = splat8 0x0d`, `v12 = v13 = 0`, `v14 = splat32 (baseIdxOf 0)`,
    `v15 = splat32 (baseIdxOf 0 + 32)`, `v29 = splat8 0x3c`, `v30 = splat32 64`; memory
    (`P`, arbitrary) is untouched; only `x9`, `x10`, flags, `v8..v15`, `v24..v31` are written. -/
theorem stage1_setup_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + 0x98#64) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check_nobs) s P
      (sepPost (SetupPost lutBase s) P) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact stage1_setup_exit_spec base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29 hlt
  · exact stage1_setup_loop_spec base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29 hlt

/-! ## 2. Block load at the three loop heads -/

private theorem load_block_nobs (base : BitVec 64) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = base + 0x1a0#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (base + 0x1a8#64) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          sf.readVReg128 0#5 = blockChunk bs 0 ∧ sf.readVReg128 1#5 = blockChunk bs 1 ∧
          sf.readVReg128 2#5 = blockChunk bs 2 ∧ sf.readVReg128 3#5 = blockChunk bs 3 ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  have hf190 := stage1_fetch base stage1_decode_0x1a0
  have hf194 := stage1_fetch base stage1_decode_0x1a4
  generalize stage1WordsProgram base = prog at *
  simp only [LoadFrame, GprsEq, VregsEq, loadGprs, loadVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [bytesAt_64_eq p bs hlen]
  sym_block
  wp_done

private theorem load_block_utf8 (base : BitVec 64) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = base + 0x5e0#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (base + 0x5e8#64) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          sf.readVReg128 0#5 = blockChunk bs 0 ∧ sf.readVReg128 1#5 = blockChunk bs 1 ∧
          sf.readVReg128 2#5 = blockChunk bs 2 ∧ sf.readVReg128 3#5 = blockChunk bs 3 ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  have hf580 := stage1_fetch base stage1_decode_0x5e0
  have hf584 := stage1_fetch base stage1_decode_0x5e4
  generalize stage1WordsProgram base = prog at *
  simp only [LoadFrame, GprsEq, VregsEq, loadGprs, loadVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [bytesAt_64_eq p bs hlen]
  sym_block
  wp_done

private theorem load_block_bs (base : BitVec 64) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = base + 0xbe0#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (base + 0xbe8#64) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          sf.readVReg128 0#5 = blockChunk bs 0 ∧ sf.readVReg128 1#5 = blockChunk bs 1 ∧
          sf.readVReg128 2#5 = blockChunk bs 2 ∧ sf.readVReg128 3#5 = blockChunk bs 3 ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  have hfb10 := stage1_fetch base stage1_decode_0xbe0
  have hfb14 := stage1_fetch base stage1_decode_0xbe4
  generalize stage1WordsProgram base = prog at *
  simp only [LoadFrame, GprsEq, VregsEq, loadGprs, loadVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [bytesAt_64_eq p bs hlen]
  sym_block
  wp_done

/-- **2. Block load, chunk form** (`loopHeadPC base m` → `processPC base m`):
    `ldp q0, q1, [x0], #32; ldp q2, q3, [x0], #32`; `q0..q3` are the four little-endian 128-bit
    words of `bs`. -/
theorem load_block_chunks_spec (base : BitVec 64) (m : Mode) (s : State) (F : SepProp)
    (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = loopHeadPC base m) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (processPC base m) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          sf.readVReg128 0#5 = blockChunk bs 0 ∧ sf.readVReg128 1#5 = blockChunk bs 1 ∧
          sf.readVReg128 2#5 = blockChunk bs 2 ∧ sf.readVReg128 3#5 = blockChunk bs 3 ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  cases m
  · exact load_block_nobs base s F p bs hlen hpc hrun hx0
  · exact load_block_utf8 base s F p bs hlen hpc hrun hx0
  · exact load_block_bs base s F p bs hlen hpc hrun hx0

/-- **2. Block load** (`loopHeadPC base m` → `processPC base m`). Byte lane `i` of `v[c]` is input
    byte `16 * c + i`; `x0` advances by 64; memory and every other register are unchanged. -/
theorem load_block_spec (base : BitVec 64) (m : Mode) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = loopHeadPC base m) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (processPC base m) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 0#5) i = bs[i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 1#5) i = bs[16 + i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 2#5) i = bs[32 + i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 3#5) i = bs[48 + i.val]'(by omega)) ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  refine SepWP.mono (load_block_chunks_spec base m s F p bs hlen hpc hrun hx0) ?_
  intro sf Pf _ _ ⟨⟨h0, c0, c1, c2, c3, hfr⟩, hent⟩
  refine ⟨⟨h0, ?_, ?_, ?_, ?_, hfr⟩, hent⟩
  · intro i; rw [c0, lane8_blockChunk bs hlen 0 (by omega)]; simp
  · intro i; rw [c1, lane8_blockChunk bs hlen 1 (by omega)]
  · intro i; rw [c2, lane8_blockChunk bs hlen 2 (by omega)]
  · intro i; rw [c3, lane8_blockChunk bs hlen 3 (by omega)]

/-- The block load preserves the loop-invariant constants. -/
theorem commonConsts_of_loadFrame {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : LoadFrame s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.1 (by simp [commonConstGprs, loadGprs]))
    (vregsEq_sub hf.2.2.2 (by decide))

/-! ## 3. Loop tails -/

theorem add4s_splat32 (a b : BitVec 32) : add4s (splat32 a) (splat32 b) = splat32 (a + b) := by
  apply eq_of_lane32_eq
  intro i
  rw [lane32_add4s, lane32_splat32, lane32_splat32, lane32_splat32]

/-- `add.4s v, v, w` as the raw lane arithmetic the semantics produces. -/
private def rawAdd (v w : BitVec 128) : BitVec 128 :=
  0#128 ||| ((v >>> 0 &&& 4294967295#128) + (w >>> 0 &&& 4294967295#128) &&& 4294967295#128) <<< 0 |||
    ((v >>> 32 &&& 4294967295#128) + (w >>> 32 &&& 4294967295#128) &&& 4294967295#128) <<< 32 |||
    ((v >>> 64 &&& 4294967295#128) + (w >>> 64 &&& 4294967295#128) &&& 4294967295#128) <<< 64 |||
    ((v >>> 96 &&& 4294967295#128) + (w >>> 96 &&& 4294967295#128) &&& 4294967295#128) <<< 96

private theorem rawAdd_eq (v w : BitVec 128) : rawAdd v w = add4s v w := by
  apply eq_of_lane32_eq
  intro i
  rw [lane32_add4s]
  rcases i with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with h | h | h | h <;> subst h <;>
    simp only [lane32, rawAdd, Nat.reduceMul] <;> bv_decide

/-- `add.4s v, v, (movi.4s #64)` as the raw lane arithmetic the semantics produces. -/
private def bump64 (v : BitVec 128) : BitVec 128 :=
  0#128 ||| ((v >>> 0 &&& 4294967295#128) + 64#128 &&& 4294967295#128) <<< 0 |||
    ((v >>> 32 &&& 4294967295#128) + 64#128 &&& 4294967295#128) <<< 32 |||
    ((v >>> 64 &&& 4294967295#128) + 64#128 &&& 4294967295#128) <<< 64 |||
    ((v >>> 96 &&& 4294967295#128) + 64#128 &&& 4294967295#128) <<< 96

private theorem bump64_eq (v : BitVec 128) : bump64 v = add4s v (splat32 64#32) := by
  apply eq_of_lane32_eq
  intro i
  rw [lane32_add4s, lane32_splat32]
  rcases i with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with h | h | h | h <;> subst h <;>
    simp only [lane32, bump64, Nat.reduceMul] <;> bv_decide

/-- The two index vectors `v14`, `v15` are bumped lane-wise by `w`. -/
def IdxBump (w : BitVec 128) (s sf : State) : Prop :=
  sf.readVReg128 14#5 = add4s (s.readVReg128 14#5) w ∧
  sf.readVReg128 15#5 = add4s (s.readVReg128 15#5) w

/-- With stride `splat32 64`, `v14 = splat32 b` and `v15 = splat32 (b + 32)` advance to
    `splat32 (b + 64)` and `splat32 (b + 64 + 32)`. -/
theorem IdxBump.splat {w : BitVec 128} {s sf : State} {b : BitVec 32} (h : IdxBump w s sf)
    (hw : w = splat32 64#32)
    (h14 : s.readVReg128 14#5 = splat32 b) (h15 : s.readVReg128 15#5 = splat32 (b + 32#32)) :
    sf.readVReg128 14#5 = splat32 (b + 64#32) ∧
    sf.readVReg128 15#5 = splat32 (b + 64#32 + 32#32) := by
  obtain ⟨a14, a15⟩ := h
  subst hw
  rw [a14, a15, h14, h15, add4s_splat32, add4s_splat32]
  refine ⟨rfl, ?_⟩
  congr 1
  bv_omega

/-- Frame of `.Lnobs_flatten_done`: `sp`, every GPR and every SIMD register
    except `v14`, `v15` are unchanged. (Flags are written by `cmp`.) -/
def IdxFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq idxKeepVregs s sf

/-- Postcondition of `.Lnobs_flatten_done` (stride register `v30`). -/
def NobsDonePost (s sf : State) : Prop :=
  IdxBump (s.readVReg128 30#5) s sf ∧ IdxFrame s sf

/-- Postcondition of `.Lbs_flatten_done` stay path (stride register `v11`). -/
def BsDonePost (s sf : State) : Prop :=
  IdxBump (s.readVReg128 11#5) s sf ∧
  sf.sp = s.sp ∧ GprsEq bsDoneGprs s sf ∧ VregsEq idxKeepVregs s sf

/-- Postcondition of `.Lbs_flatten_done` → `.Lbs_to_mode0` switch path. -/
def BsToMode0Post (s sf : State) : Prop :=
  IdxBump (s.readVReg128 11#5) s sf ∧
  sf.readVReg128 29#5 = splat8 0x3c#8 ∧
  sf.readVReg128 30#5 = splat32 64#32 ∧
  sf.readVReg128 11#5 = splat8 0x0d#8 ∧
  sf.readReg64 .x19 = 0#64 ∧
  sf.sp = s.sp ∧ GprsEq bsToMode0Gprs s sf ∧ VregsEq bsToMode0Vregs s sf

/-- Postcondition of `.Lutf8_nobs_done` stay path: `x26 += 64`; `sp`, every other GPR
    except `x13`, `x26` and every SIMD register are unchanged. -/
def Utf8DonePost (s sf : State) : Prop :=
  sf.readReg64 .x26 = s.readReg64 .x26 + 64#64 ∧
  sf.sp = s.sp ∧ GprsEq utf8DoneGprs s sf ∧ VregsEq allVregs s sf

/-- Postcondition of `.Lutf8_nobs_done` → `.Lutf8_to_mode0` switch path. -/
def Utf8ToMode0Post (bmap : BitVec 64) (s sf : State) : Prop :=
  sf.readVReg128 14#5 = splat32 ((s.readReg64 .x26 + 64#64).truncate 32) ∧
  sf.readVReg128 15#5 = splat32 ((s.readReg64 .x26 + 64#64).truncate 32 + 32#32) ∧
  sf.readReg64 .x24 = 0#64 ∧
  sf.readVReg128 30#5 = splat32 64#32 ∧
  sf.readReg64 .x26 = bmap + (s.readReg64 .x26 + 64#64).sshiftRight 3 + 32#64 ∧
  sf.readReg64 .x19 = 0#64 ∧
  sf.sp = s.sp ∧ GprsEq utf8ToMode0Gprs s sf ∧ VregsEq utf8ToMode0Vregs s sf

private theorem sl_state_setPC_self {s : State} {p : BitVec 64} (h : s.pc = p) : s = s.setPC p := by
  subst h; cases s; rfl

private theorem sl_dup4s
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {x : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b00100#5 0b0001#4 rn rd))
    (hr : (rn == 31#5) = false) (hx : s.readReg64 (.gpr rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      ((s.writeVReg128 rd (splat32 (x.truncate 32))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rn = .gpr rn := by simp [Reg.fromZRBits, hr]
  subst hx hk
  refine step_dup4s (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

private theorem sle64_false_of_lt {a b : BitVec 64} (hlt : a.toNat < b.toNat) (hb : b.toNat ≤ 64) :
    b.sle a = false := by
  simp only [BitVec.sle, BitVec.toInt, decide_eq_false_iff_not]
  omega

private theorem sle64_true_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) (ha : a.toNat ≤ 64) :
    b.sle a = true := by
  simp only [BitVec.sle, BitVec.toInt, decide_eq_true_eq]
  omega

/-- **`.Lnobs_flatten_done`, back-edge taken** (`base + Stage1Labels.nobs_flatten_done` → `base + Stage1Labels.main_loop`). -/
theorem nobs_flatten_done_loop_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.nobs_flatten_done) (hrun : s.status = .Running)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s P
      (sepPost (NobsDonePost s) P) := by
  change s.pc = base + 0x3cc#64 at hpc
  show SepWP _ (base + 0x1a0#64) _ _ _
  have hf3cc := stage1_fetch base stage1_decode_0x3cc
  have hf3d0 := stage1_fetch base stage1_decode_0x3d0
  have hf3d4 := stage1_fetch base stage1_decode_0x3d4
  have hf3d8 := stage1_fetch base stage1_decode_0x3d8
  generalize stage1WordsProgram base = prog at *
  unfold NobsDonePost IdxBump IdxFrame
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, allGprs, idxKeepVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lnobs_flatten_done`, fall-through** (`base + Stage1Labels.nobs_flatten_done` → `base + Stage1Labels.tail_check_nobs`). -/
theorem nobs_flatten_done_exit_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.nobs_flatten_done) (hrun : s.status = .Running)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_nobs) s P
      (sepPost (NobsDonePost s) P) := by
  change s.pc = base + 0x3cc#64 at hpc
  show SepWP _ (base + 0x3dc#64) _ _ _
  have hf3cc := stage1_fetch base stage1_decode_0x3cc
  have hf3d0 := stage1_fetch base stage1_decode_0x3d0
  have hf3d4 := stage1_fetch base stage1_decode_0x3d4
  have hf3d8 := stage1_fetch base stage1_decode_0x3d8
  generalize stage1WordsProgram base = prog at *
  unfold NobsDonePost IdxBump IdxFrame
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, allGprs, idxKeepVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

/-- **3. `.Lnobs_flatten_done`** (`base + Stage1Labels.nobs_flatten_done` → `loopHeadPC base .nobs` if `x0 <u x1`, else
    `tailCheckPC base .nobs`). Memory (`P`, arbitrary) is untouched. -/
theorem nobs_flatten_done_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.nobs_flatten_done) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base .nobs
        else tailCheckPC base .nobs) s P
      (sepPost (NobsDonePost s) P) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact nobs_flatten_done_exit_spec base s P hpc hrun hlt
  · exact nobs_flatten_done_loop_spec base s P hpc hrun hlt

/-- **`.Lbs_flatten_done`, stay, back-edge taken** (`0xe80` → `0xbe0` `.Lbs_loop`). -/
theorem bs_flatten_done_stay_loop_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_loop) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (BsDonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  change s.pc = base + 0xe80#64 at hpc
  show SepWP _ (base + 0xbe0#64) _ _ _
  have hfe80 := stage1_fetch base stage1_decode_0xe80
  have hfe84 := stage1_fetch base stage1_decode_0xe84
  have hfe88 := stage1_fetch base stage1_decode_0xe88
  have hfe8c := stage1_fetch base stage1_decode_0xe8c
  have hfe90 := stage1_fetch base stage1_decode_0xe90
  have hfe94 := stage1_fetch base stage1_decode_0xe94
  have hfe98 := stage1_fetch base stage1_decode_0xe98
  have hsle : thresh.sle (s.readReg64 .x19) = false := sle64_false_of_lt hlt_th hth
  generalize stage1WordsProgram base = prog at *
  unfold BsDonePost IdxBump
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, bsDoneGprs, idxKeepVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lbs_flatten_done`, stay, fall-through** (`0xe80` → `0xe9c` `.Ltail_check_bs`). -/
theorem bs_flatten_done_stay_exit_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_bs) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (BsDonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  change s.pc = base + 0xe80#64 at hpc
  show SepWP _ (base + 0xe9c#64) _ _ _
  have hfe80 := stage1_fetch base stage1_decode_0xe80
  have hfe84 := stage1_fetch base stage1_decode_0xe84
  have hfe88 := stage1_fetch base stage1_decode_0xe88
  have hfe8c := stage1_fetch base stage1_decode_0xe8c
  have hfe90 := stage1_fetch base stage1_decode_0xe90
  have hfe94 := stage1_fetch base stage1_decode_0xe94
  have hfe98 := stage1_fetch base stage1_decode_0xe98
  have hsle : thresh.sle (s.readReg64 .x19) = false := sle64_false_of_lt hlt_th hth
  generalize stage1WordsProgram base = prog at *
  unfold BsDonePost IdxBump
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, bsDoneGprs, idxKeepVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

/-- **3. `.Lbs_flatten_done` (stay in Mode 1)**: `x19 < thresh`. -/
theorem bs_flatten_done_stay_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base .bs
        else tailCheckPC base .bs) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (BsDonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact bs_flatten_done_stay_exit_spec base s F spv thresh hpc hrun hsp halign hlt_th hth hlt
  · exact bs_flatten_done_stay_loop_spec base s F spv thresh hpc hrun hsp halign hlt_th hth hlt

/-- **`.Lbs_flatten_done` → `.Lbs_to_mode0`, back-edge taken** (`0xe80` → `0x1a0` `.Lmain_loop`). -/
theorem bs_flatten_done_switch_loop_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh stayOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge_th : thresh.toNat ≤ (s.readReg64 .x19).toNat) (hx19 : (s.readReg64 .x19).toNat ≤ 64)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (BsToMode0Post s)
        (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  change s.pc = base + 0xe80#64 at hpc
  show SepWP _ (base + 0x1a0#64) _ _ _
  have hfe80 := stage1_fetch base stage1_decode_0xe80
  have hfe84 := stage1_fetch base stage1_decode_0xe84
  have hfe88 := stage1_fetch base stage1_decode_0xe88
  have hfe8c := stage1_fetch base stage1_decode_0xe8c
  have hfe90 := stage1_fetch base stage1_decode_0xe90
  have hfed8 := stage1_fetch base stage1_decode_0xed8
  have hfedc := stage1_fetch base stage1_decode_0xedc
  have hfee0 := stage1_fetch base stage1_decode_0xee0
  have hfee4 := stage1_fetch base stage1_decode_0xee4
  have hfee8 := stage1_fetch base stage1_decode_0xee8
  have hfeec := stage1_fetch base stage1_decode_0xeec
  have hfef0 := stage1_fetch base stage1_decode_0xef0
  have hsle : thresh.sle (s.readReg64 .x19) = true := sle64_true_of_le hge_th hx19
  generalize stage1WordsProgram base = prog at *
  unfold BsToMode0Post IdxBump
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, bsToMode0Gprs, bsToMode0Vregs, splat8, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lbs_flatten_done` → `.Lbs_to_mode0`, tail check** (`0xe80` → `0x3dc` `.Ltail_check_nobs`). -/
theorem bs_flatten_done_switch_exit_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh stayOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge_th : thresh.toNat ≤ (s.readReg64 .x19).toNat) (hx19 : (s.readReg64 .x19).toNat ≤ 64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_nobs) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (BsToMode0Post s)
        (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  change s.pc = base + 0xe80#64 at hpc
  show SepWP _ (base + 0x3dc#64) _ _ _
  have hfe80 := stage1_fetch base stage1_decode_0xe80
  have hfe84 := stage1_fetch base stage1_decode_0xe84
  have hfe88 := stage1_fetch base stage1_decode_0xe88
  have hfe8c := stage1_fetch base stage1_decode_0xe8c
  have hfe90 := stage1_fetch base stage1_decode_0xe90
  have hfed8 := stage1_fetch base stage1_decode_0xed8
  have hfedc := stage1_fetch base stage1_decode_0xedc
  have hfee0 := stage1_fetch base stage1_decode_0xee0
  have hfee4 := stage1_fetch base stage1_decode_0xee4
  have hfee8 := stage1_fetch base stage1_decode_0xee8
  have hfeec := stage1_fetch base stage1_decode_0xeec
  have hfef0 := stage1_fetch base stage1_decode_0xef0
  have hfef4 := stage1_fetch base stage1_decode_0xef4
  have hsle : thresh.sle (s.readReg64 .x19) = true := sle64_true_of_le hge_th hx19
  generalize stage1WordsProgram base = prog at *
  unfold BsToMode0Post IdxBump
  rw [← rawAdd_eq, ← rawAdd_eq]
  unfold rawAdd
  simp only [GprsEq, VregsEq, bsToMode0Gprs, bsToMode0Vregs, splat8, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **3. `.Lbs_flatten_done` (return to Mode 0)**: `x19 ≥ thresh`. -/
theorem bs_flatten_done_switch_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh stayOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_flatten_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge_th : thresh.toNat ≤ (s.readReg64 .x19).toNat) (hx19 : (s.readReg64 .x19).toNat ≤ 64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base .nobs
        else tailCheckPC base .nobs) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (BsToMode0Post s)
        (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact bs_flatten_done_switch_exit_spec base s F spv thresh stayOld hpc hrun hsp halign hge_th hx19 hlt
  · exact bs_flatten_done_switch_loop_spec base s F spv thresh stayOld hpc hrun hsp halign hge_th hx19 hlt

/-- **`.Lutf8_nobs_done`, stay, back-edge taken** (`0x8ec` → `0x5e0` `.Lutf8_nobs_loop`). -/
theorem utf8_nobs_done_stay_loop_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_loop) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (Utf8DonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  change s.pc = base + 0x8ec#64 at hpc
  show SepWP _ (base + 0x5e0#64) _ _ _
  have hf8ec := stage1_fetch base stage1_decode_0x8ec
  have hf8f0 := stage1_fetch base stage1_decode_0x8f0
  have hf8f4 := stage1_fetch base stage1_decode_0x8f4
  have hf8f8 := stage1_fetch base stage1_decode_0x8f8
  have hf8fc := stage1_fetch base stage1_decode_0x8fc
  have hf900 := stage1_fetch base stage1_decode_0x900
  have hsle : thresh.sle (s.readReg64 .x19) = false := sle64_false_of_lt hlt_th hth
  generalize stage1WordsProgram base = prog at *
  unfold Utf8DonePost
  simp only [GprsEq, VregsEq, utf8DoneGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- **`.Lutf8_nobs_done`, stay, fall-through** (`0x8ec` → `0x904` `.Ltail_check_utf8`). -/
theorem utf8_nobs_done_stay_exit_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_utf8) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (Utf8DonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  change s.pc = base + 0x8ec#64 at hpc
  show SepWP _ (base + 0x904#64) _ _ _
  have hf8ec := stage1_fetch base stage1_decode_0x8ec
  have hf8f0 := stage1_fetch base stage1_decode_0x8f0
  have hf8f4 := stage1_fetch base stage1_decode_0x8f4
  have hf8f8 := stage1_fetch base stage1_decode_0x8f8
  have hf8fc := stage1_fetch base stage1_decode_0x8fc
  have hf900 := stage1_fetch base stage1_decode_0x900
  have hsle : thresh.sle (s.readReg64 .x19) = false := sle64_false_of_lt hlt_th hth
  generalize stage1WordsProgram base = prog at *
  unfold Utf8DonePost
  simp only [GprsEq, VregsEq, utf8DoneGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- **3. `.Lutf8_nobs_done` (stay in Mode 2)**: `x19 < thresh`. -/
theorem utf8_nobs_done_stay_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt_th : (s.readReg64 .x19).toNat < thresh.toNat) (hth : thresh.toNat ≤ 64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base .utf8
        else tailCheckPC base .utf8) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (Utf8DonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact utf8_nobs_done_stay_exit_spec base s F spv thresh hpc hrun hsp halign hlt_th hth hlt
  · exact utf8_nobs_done_stay_loop_spec base s F spv thresh hpc hrun hsp halign hlt_th hth hlt

/-- Helper: `0x8ec` → `0x940` (`.Lutf8_to_mode0`) when `x19 ≥ thresh`. -/
private theorem utf8_nobs_done_to_mode0_head (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh : BitVec 64)
    (hpc : s.pc = base + 0x8ec#64) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge_th : thresh.toNat ≤ (s.readReg64 .x19).toNat) (hx19 : (s.readReg64 .x19).toNat ≤ 64) :
    SepWP (stage1WordsProgram base) (base + 0x940#64) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      (sepPost (Utf8DonePost s) (((spv + 48#64) ↦₆₄ thresh) ∗ F)) := by
  have hf8ec := stage1_fetch base stage1_decode_0x8ec
  have hf8f0 := stage1_fetch base stage1_decode_0x8f0
  have hf8f4 := stage1_fetch base stage1_decode_0x8f4
  have hf8f8 := stage1_fetch base stage1_decode_0x8f8
  have hsle : thresh.sle (s.readReg64 .x19) = true := sle64_true_of_le hge_th hx19
  generalize stage1WordsProgram base = prog at *
  unfold Utf8DonePost
  simp only [GprsEq, VregsEq, utf8DoneGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- Helper: `.Lutf8_to_mode0` dup part (`0x940` → `0x94c`). -/
private theorem utf8_to_mode0_dup (base : BitVec 64) (s : State) (F : SepProp)
    (hpc : s.pc = base + 0x940#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x94c#64) s F
      (sepPost (fun sf =>
          sf.readVReg128 14#5 = splat32 ((s.readReg64 .x26).truncate 32) ∧
          sf.readVReg128 15#5 = splat32 ((s.readReg64 .x26).truncate 32 + 32#32) ∧
          sf.readReg64 .x26 = s.readReg64 .x26 ∧
          sf.sp = s.sp ∧ GprsEq utf8ToMode0Gprs s sf ∧ VregsEq utf8ToMode0Vregs s sf) F) := by
  have hf940 := stage1_fetch base stage1_decode_0x940
  have hf944 := stage1_fetch base stage1_decode_0x944
  have hf948 := stage1_fetch base stage1_decode_0x948
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, utf8ToMode0Gprs, utf8ToMode0Vregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (sl_state_setPC_self hpc) ?_
  refine sl_dup4s (k := 0x940#64) (k' := 0x944#64) (by wp_norm_lhs) hf940 rfl (by wp_norm_lhs) (by decide) ?_
  wp_step
  refine sl_dup4s (k := 0x948#64) (k' := 0x94c#64) (by wp_norm_lhs) hf948 rfl (by wp_norm_lhs) (by decide) ?_
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?v14, ?v15, ?rest⟩, Entails.refl _⟩
  case rest => and_intros <;> wp_norm_lhs
  case v14 => wp_norm_lhs
  case v15 => wp_norm_lhs

/-- Helper: `.Lutf8_to_mode0` tail (`0x94c` → `.Lmain_loop` or `.Ltail_check_nobs`). -/
private theorem utf8_to_mode0_tail_loop (base : BitVec 64) (s : State) (F : SepProp)
    (spv bmap stayOld : BitVec 64)
    (hpc : s.pc = base + 0x94c#64) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x24 = 0#64 ∧
          sf.readVReg128 30#5 = splat32 64#32 ∧
          sf.readReg64 .x26 = bmap + (s.readReg64 .x26).sshiftRight 3 + 32#64 ∧
          sf.readReg64 .x19 = 0#64 ∧
          sf.readVReg128 14#5 = s.readVReg128 14#5 ∧
          sf.readVReg128 15#5 = s.readVReg128 15#5 ∧
          sf.sp = s.sp ∧ GprsEq utf8ToMode0Gprs s sf ∧ VregsEq utf8ToMode0Vregs s sf)
        (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  show SepWP _ (base + 0x1a0#64) _ _ _
  have hf94c := stage1_fetch base stage1_decode_0x94c
  have hf950 := stage1_fetch base stage1_decode_0x950
  have hf954 := stage1_fetch base stage1_decode_0x954
  have hf958 := stage1_fetch base stage1_decode_0x958
  have hf95c := stage1_fetch base stage1_decode_0x95c
  have hf960 := stage1_fetch base stage1_decode_0x960
  have hf964 := stage1_fetch base stage1_decode_0x964
  have hf968 := stage1_fetch base stage1_decode_0x968
  have hf96c := stage1_fetch base stage1_decode_0x96c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, utf8ToMode0Gprs, utf8ToMode0Vregs, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

private theorem utf8_to_mode0_tail_exit (base : BitVec 64) (s : State) (F : SepProp)
    (spv bmap stayOld : BitVec 64)
    (hpc : s.pc = base + 0x94c#64) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check_nobs) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x24 = 0#64 ∧
          sf.readVReg128 30#5 = splat32 64#32 ∧
          sf.readReg64 .x26 = bmap + (s.readReg64 .x26).sshiftRight 3 + 32#64 ∧
          sf.readReg64 .x19 = 0#64 ∧
          sf.readVReg128 14#5 = s.readVReg128 14#5 ∧
          sf.readVReg128 15#5 = s.readVReg128 15#5 ∧
          sf.sp = s.sp ∧ GprsEq utf8ToMode0Gprs s sf ∧ VregsEq utf8ToMode0Vregs s sf)
        (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  show SepWP _ (base + 0x3dc#64) _ _ _
  have hf94c := stage1_fetch base stage1_decode_0x94c
  have hf950 := stage1_fetch base stage1_decode_0x950
  have hf954 := stage1_fetch base stage1_decode_0x954
  have hf958 := stage1_fetch base stage1_decode_0x958
  have hf95c := stage1_fetch base stage1_decode_0x95c
  have hf960 := stage1_fetch base stage1_decode_0x960
  have hf964 := stage1_fetch base stage1_decode_0x964
  have hf968 := stage1_fetch base stage1_decode_0x968
  have hf96c := stage1_fetch base stage1_decode_0x96c
  have hf970 := stage1_fetch base stage1_decode_0x970
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, utf8ToMode0Gprs, utf8ToMode0Vregs, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  sym_block
  wp_done

/-- **3. `.Lutf8_nobs_done` (return to Mode 0)**: `x19 ≥ thresh`. -/
theorem utf8_nobs_done_switch_spec (base : BitVec 64) (s : State) (F : SepProp)
    (spv bmap thresh stayOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_done) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hge_th : thresh.toNat ≤ (s.readReg64 .x19).toNat) (hx19 : (s.readReg64 .x19).toNat ≤ 64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then loopHeadPC base .nobs
        else tailCheckPC base .nobs) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      (sepPost (Utf8ToMode0Post bmap s)
        (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
          ((spv + 56#64) ↦₆₄ s.readReg64 .x0) ∗ F)) := by
  refine SepWP.seq (SepWP.weaken_pre (Entails.of_eq (by ac_rfl))
    (utf8_nobs_done_to_mode0_head base s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ stayOld) ∗ F)
      spv thresh hpc hrun hsp halign hge_th hx19)) ?_
  intro s1 P1 hpc1 hrun1 ⟨⟨h1_26, h1_sp, h1_g, h1_v⟩, hent1⟩
  refine SepWP.weaken_pre hent1 ?_
  refine SepWP.seq (utf8_to_mode0_dup base s1 _ hpc1 hrun1) ?_
  intro s2 P2 hpc2 hrun2 ⟨⟨h2_14, h2_15, h2_26, h2_sp, h2_g, h2_v⟩, hent2⟩
  refine SepWP.weaken_pre hent2 ?_
  have h2_0 : s2.readReg64 .x0 = s.readReg64 .x0 :=
    (gkeep h2_g .x0).trans (gkeep h1_g .x0)
  have h2_1 : s2.readReg64 .x1 = s.readReg64 .x1 :=
    (gkeep h2_g .x1).trans (gkeep h1_g .x1)
  have h2_sp' : s2.sp = spv := h2_sp.trans (h1_sp.trans hsp)
  have hg12 : GprsEq utf8ToMode0Gprs s s2 :=
    gprsEq_trans (gprsEq_sub h1_g (by simp [utf8DoneGprs, utf8ToMode0Gprs])) h2_g
  have hv12 : VregsEq utf8ToMode0Vregs s s2 :=
    vregsEq_trans (vregsEq_sub h1_v) h2_v
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt2 : (s2.readReg64 .x0).ult (s2.readReg64 .x1) = false := by rw [h2_0, h2_1]; exact hlt
    have htail := utf8_to_mode0_tail_exit base s2 (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      spv bmap stayOld hpc2 hrun2 h2_sp' halign hlt2
    refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) htail) ?_
    intro sf Pf _ _ ⟨⟨f24, f30, f26, f19, f14, f15, fsp, fg, fv⟩, hentf⟩
    rw [h2_0] at hentf
    refine ⟨⟨?_, ?_, f24, f30, ?_, f19, fsp.trans (h2_sp.trans h1_sp),
      gprsEq_trans hg12 fg, vregsEq_trans hv12 fv⟩,
      Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩
    · rw [f14, h2_14, h1_26]
    · rw [f15, h2_15, h1_26]
    · rw [f26, h2_26, h1_26]
  · simp only [↓reduceIte]
    have hlt2 : (s2.readReg64 .x0).ult (s2.readReg64 .x1) = true := by rw [h2_0, h2_1]; exact hlt
    have htail := utf8_to_mode0_tail_loop base s2 (((spv + 48#64) ↦₆₄ thresh) ∗ F)
      spv bmap stayOld hpc2 hrun2 h2_sp' halign hlt2
    refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) htail) ?_
    intro sf Pf _ _ ⟨⟨f24, f30, f26, f19, f14, f15, fsp, fg, fv⟩, hentf⟩
    rw [h2_0] at hentf
    refine ⟨⟨?_, ?_, f24, f30, ?_, f19, fsp.trans (h2_sp.trans h1_sp),
      gprsEq_trans hg12 fg, vregsEq_trans hv12 fv⟩,
      Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩
    · rw [f14, h2_14, h1_26]
    · rw [f15, h2_15, h1_26]
    · rw [f26, h2_26, h1_26]

/-- `.Lnobs_flatten_done` preserves the loop-invariant constants. -/
theorem commonConsts_of_idxFrame {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : IdxFrame s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.1 (by simp [commonConstGprs, allGprs]))
    (vregsEq_sub hf.2.2 (by decide))

/-- `.Lbs_flatten_done` (stay) preserves the loop-invariant constants. -/
theorem commonConsts_of_bsDonePost {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : BsDonePost s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.1 (by simp [commonConstGprs, bsDoneGprs]))
    (vregsEq_sub hf.2.2.2 (by decide))

/-- `.Lbs_flatten_done` → `.Lbs_to_mode0` preserves the loop-invariant constants. -/
theorem commonConsts_of_bsToMode0Post {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : BsToMode0Post s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.2.2.2.2.1 (by simp [commonConstGprs, bsToMode0Gprs]))
    (vregsEq_sub hf.2.2.2.2.2.2.2 (by decide))

/-- `.Lutf8_nobs_done` (stay) preserves the loop-invariant constants. -/
theorem commonConsts_of_utf8DonePost {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : Utf8DonePost s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.1 (by simp [commonConstGprs, utf8DoneGprs]))
    (vregsEq_sub hf.2.2.2 (by decide))

/-- `.Lutf8_nobs_done` → `.Lutf8_to_mode0` preserves the loop-invariant constants. -/
theorem commonConsts_of_utf8ToMode0Post {lutBase bmap : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : Utf8ToMode0Post bmap s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.2.2.2.2.2.1 (by simp [commonConstGprs, utf8ToMode0Gprs]))
    (vregsEq_sub hf.2.2.2.2.2.2.2.2 (by decide))

/-! ## 4. Drain-loop control -/

/-- **4a. `.Ldrain_ring`** (`base + Stage1Labels.drain_ring` → `base + Stage1Labels.drain_loop`):
    `mov x14, #4`. Everything else (including flags) is unchanged. -/
theorem drain_ring_entry_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.drain_ring) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_loop) s P
      (sepPost (fun sf => sf.readReg64 .x14 = 4#64 ∧ sf.sp = s.sp ∧ sf.pstate = s.pstate ∧
          GprsEq drainGprs s sf ∧ VregsEq allVregs s sf) P) := by
  change s.pc = base + 0x1174#64 at hpc
  show SepWP _ (base + 0x1178#64) _ _ _
  have hf1068 := stage1_fetch base stage1_decode_0x1174
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, drainGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- **4b. Drain-loop head** (`base + Stage1Labels.drain_loop` → `base + 0x1184#64`):
    `ldr x10, [sp, x16]; add x16, x16, #8; and x16, x16, #24`. Pops ring slot `i` into `x10` and
    advances the ring cursor; the ring memory is unchanged. -/
theorem drain_loop_head_spec (base : BitVec 64) (s : State) (F : SepProp) (spv : BitVec 64)
    (r : Fin 4 → BitVec 64) (i : Fin 4)
    (hpc : s.pc = base + Stage1Labels.drain_loop) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * i.val)) :
    SepWP (stage1WordsProgram base) (base + 0x1184#64) s (ringMem spv r ∗ F)
      (sepPost (fun sf => sf.readReg64 .x10 = r i ∧
          sf.readReg64 .x16 = (BitVec.ofNat 64 (8 * i.val) + 8#64) &&& 24#64 ∧
          sf.sp = s.sp ∧ sf.pstate = s.pstate ∧
          GprsEq drainHeadGprs s sf ∧ VregsEq allVregs s sf)
        (ringMem spv r ∗ F)) := by
  change s.pc = base + 0x1178#64 at hpc
  have hf106c := stage1_fetch base stage1_decode_0x1178
  have hf1070 := stage1_fetch base stage1_decode_0x117c
  have hf1074 := stage1_fetch base stage1_decode_0x1180
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, drainHeadGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [ringMem_focus spv r i]
  generalize BitVec.ofNat 64 (8 * i.val) = off at *
  sym_block
  wp_done

/-- Postcondition of the drain-loop tail. -/
def DrainTailPost (s sf : State) : Prop :=
  IdxBump (splat32 64#32) s sf ∧
  sf.readReg64 .x14 = s.readReg64 .x14 - 1#64 ∧
  sf.sp = s.sp ∧ GprsEq drainGprs s sf ∧ VregsEq drainTailVregs s sf

/-- **Drain-loop tail, back-edge taken** (`base + 0x12b8#64` → `base + Stage1Labels.drain_loop`). -/
theorem drain_loop_tail_loop_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x12b8#64) (hrun : s.status = .Running)
    (hne : s.readReg64 .x14 - 1#64 ≠ 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_loop) s P
      (sepPost (DrainTailPost s) P) := by
  show SepWP _ (base + 0x1178#64) _ _ _
  have hf11ac := stage1_fetch base stage1_decode_0x12b8
  have hf11b0 := stage1_fetch base stage1_decode_0x12bc
  have hf11b4 := stage1_fetch base stage1_decode_0x12c0
  have hf11b8 := stage1_fetch base stage1_decode_0x12c4
  have hf11bc := stage1_fetch base stage1_decode_0x12c8
  generalize stage1WordsProgram base = prog at *
  unfold DrainTailPost IdxBump
  rw [← bump64_eq, ← bump64_eq]
  unfold bump64
  simp only [GprsEq, VregsEq, drainGprs, drainTailVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  have hne' : s.readReg64 .x14 ≠ 1#64 := by
    intro h; apply hne; rw [h]; rfl
  sym_block
  wp_done

/-- **Drain-loop tail, fall-through** (`base + 0x12b8#64` → `base + Stage1Labels.finish`). -/
theorem drain_loop_tail_exit_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x12b8#64) (hrun : s.status = .Running)
    (heq : s.readReg64 .x14 - 1#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.finish) s P
      (sepPost (DrainTailPost s) P) := by
  show SepWP _ (base + 0x12cc#64) _ _ _
  have hf11ac := stage1_fetch base stage1_decode_0x12b8
  have hf11b0 := stage1_fetch base stage1_decode_0x12bc
  have hf11b4 := stage1_fetch base stage1_decode_0x12c0
  have hf11b8 := stage1_fetch base stage1_decode_0x12c4
  have hf11bc := stage1_fetch base stage1_decode_0x12c8
  generalize stage1WordsProgram base = prog at *
  unfold DrainTailPost IdxBump
  rw [← bump64_eq, ← bump64_eq]
  unfold bump64
  simp only [GprsEq, VregsEq, drainGprs, drainTailVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  have heq' : s.readReg64 .x14 = 1#64 := by bv_omega
  sym_block
  wp_done

/-- **4c. Drain-loop tail** (`base + 0x12b8#64` → `base + Stage1Labels.drain_loop` if `x14 - 1 ≠ 0`, else
    `base + Stage1Labels.finish`): `movi v16.4s, #64; add v14.4s, v14, v16; add v15.4s, v15, v16;
    subs x14, x14, #1; b.ne .Ldrain_loop`. -/
theorem drain_loop_tail_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x12b8#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base)
      (if s.readReg64 .x14 - 1#64 ≠ 0#64 then base + Stage1Labels.drain_loop
        else base + Stage1Labels.finish) s P
      (sepPost (DrainTailPost s) P) := by
  by_cases h : s.readReg64 .x14 - 1#64 = 0#64
  · rw [if_neg (fun hn => hn h)]
    exact drain_loop_tail_exit_spec base s P hpc hrun h
  · rw [if_pos h]
    exact drain_loop_tail_loop_spec base s P hpc hrun h

/-- The drain-loop tail preserves the loop-invariant constants. -/
theorem commonConsts_of_drainTailPost {lutBase : BitVec 64} {s sf : State}
    (h : CommonConsts lutBase s) (hf : DrainTailPost s sf) : CommonConsts lutBase sf :=
  h.of_frame (gprsEq_sub hf.2.2.2.1 (by simp [commonConstGprs, drainGprs]))
    (vregsEq_sub hf.2.2.2.2 (by decide))

end SimdJson.Proofs.SetupLoopAsm
