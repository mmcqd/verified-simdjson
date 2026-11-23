import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.TailCopyAsm

/-!
# Setup, Block Load and Loop Back-Edge of `_simdjson_stage1_lut`

Three glue blocks of the machine code, stated over `stage1WordsProgram base`:

* **A** `stage1_setup_spec` (`base + 0x64#64` .. `base + 0x14c#64`): NEON / scalar constant construction and the
  loop-entry test `cmp x0, x1; b.hs .Ltail_check`.
* **B** `stage1_load_block_spec` (`base + 0x150#64` .. `base + 0x154#64`): `ldp q0, q1, [x0], #32; ldp q2, q3, [x0], #32`.
* **C** `stage1_flatten_done_spec` (`base + 0x3b8#64` .. `base + 0x3c8#64`): bump the index vectors by 64 and the
  loop back-edge `cmp x0, x1; b.lo .Lmain_loop`.
-/

namespace SimdJson.Proofs.SetupLoopAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.TailCopyAsm (bytesAt blockChunk pack128 bytesAt_64_eq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x64 → 0x154, 0x3b8 → 0x3c8]

/-! ## Register-frame vocabulary -/

/-- Every GPR `x0..x30`. -/
def allGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs the setup block does not write: all of `x0..x30` except `x9`, `x10`. -/
def setupGprs : List Reg := [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The GPRs the block load does not write: `x1..x30`. -/
def loadGprs : List Reg := [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The SIMD registers the setup block does not write: `v0..v7`, `v16..v23`. -/
def setupVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5]

/-- The SIMD registers the block load does not write: `v4..v31`. -/
def loadVregs : List (BitVec 5) := [4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- The SIMD registers `.Lflatten_done` does not write: all except `v14`, `v15`, `v16`. -/
def doneVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- All SIMD registers `v0..v31`. -/
def allVregs : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

private def vregs1 : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]
private def vregs2 : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]
private def vregs3 : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]

/-- Frame of the setup block (`base + 0x64#64` .. `base + 0x14c#64`): `sp`, every GPR except `x9`/`x10`, and
    `v0..v7`, `v16..v23` are unchanged. (Flags are written by the final `cmp`.) -/
def SetupFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq setupVregs s sf

/-- Frame of the block load (`base + 0x150#64` .. `base + 0x154#64`): `sp`, flags, `x1..x30` and `v4..v31` are
    unchanged. -/
def LoadFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ sf.pstate = s.pstate ∧ GprsEq loadGprs s sf ∧ VregsEq loadVregs s sf

/-- Frame of `.Lflatten_done` (`base + 0x3b8#64` .. `base + 0x3c8#64`): `sp`, every GPR `x0..x30` and every SIMD
    register except `v14`, `v15`, `v16` are unchanged. (Flags are written by `cmp`.) -/
def DoneFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq doneVregs s sf

private theorem gkeep {L : List Reg} {s t : State} (h : GprsEq L s t) (r : Reg)
    (hr : r ∈ L := by simp [allGprs, setupGprs, loadGprs]) : t.readReg64 r = s.readReg64 r := h r hr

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

/-! ## A. Constant setup (`base + 0x64#64` .. `base + 0x14c#64`) -/

/-- `base + 0x64#64` .. `base + 0xb0#64`: build `v8`, `v9`. -/
private theorem setup_blk1 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x64#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0xb4#64) s P
      (sepPost (fun sf => sf.readVReg128 8#5 = utf8Tbl1HiVec ∧
          sf.readVReg128 9#5 = utf8Tbl1LoVec ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregs1 s sf) P) := by
  have hf64 := stage1_fetch base stage1_decode_0x64
  have hf68 := stage1_fetch base stage1_decode_0x68
  have hf6c := stage1_fetch base stage1_decode_0x6c
  have hf70 := stage1_fetch base stage1_decode_0x70
  have hf74 := stage1_fetch base stage1_decode_0x74
  have hf78 := stage1_fetch base stage1_decode_0x78
  have hf7c := stage1_fetch base stage1_decode_0x7c
  have hf80 := stage1_fetch base stage1_decode_0x80
  have hf84 := stage1_fetch base stage1_decode_0x84
  have hf88 := stage1_fetch base stage1_decode_0x88
  have hf8c := stage1_fetch base stage1_decode_0x8c
  have hf90 := stage1_fetch base stage1_decode_0x90
  have hf94 := stage1_fetch base stage1_decode_0x94
  have hf98 := stage1_fetch base stage1_decode_0x98
  have hf9c := stage1_fetch base stage1_decode_0x9c
  have hfa0 := stage1_fetch base stage1_decode_0xa0
  have hfa4 := stage1_fetch base stage1_decode_0xa4
  have hfa8 := stage1_fetch base stage1_decode_0xa8
  have hfac := stage1_fetch base stage1_decode_0xac
  have hfb0 := stage1_fetch base stage1_decode_0xb0
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregs1, utf8Tbl1HiVec, utf8Tbl1LoVec,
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

/-- `base + 0xb4#64` .. `base + 0x100#64`: build `v10`, `v11`, `v12..v15`, `v24`. -/
private theorem setup_blk2 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0xb4#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x104#64) s P
      (sepPost (fun sf => sf.readVReg128 10#5 = utf8Tbl2HiVec ∧
          sf.readVReg128 11#5 = splat8 0x0d#8 ∧
          sf.readVReg128 12#5 = 0#128 ∧ sf.readVReg128 13#5 = 0#128 ∧
          sf.readVReg128 14#5 = splat32 0#32 ∧ sf.readVReg128 15#5 = splat32 32#32 ∧
          sf.readVReg128 24#5 = bitMaskVec ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregs2 s sf) P) := by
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
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregs2, utf8Tbl2HiVec, bitMaskVec, splat8, splat32,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_step
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_step
  wp_done

/-- `base + 0x104#64` .. `base + 0x144#64`: build `v25`, `v28..v31`, `v26`, `v27`. -/
private theorem setup_blk3 (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x104#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x148#64) s P
      (sepPost (fun sf => sf.readVReg128 25#5 = splat8 0x0f#8 ∧
          sf.readVReg128 26#5 = lowTblVec ∧ sf.readVReg128 27#5 = highTblVec ∧
          sf.readVReg128 28#5 = splat8 0x1f#8 ∧ sf.readVReg128 29#5 = splat8 0x5c#8 ∧
          sf.readVReg128 30#5 = splat8 0x60#8 ∧
          sf.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128 ∧
          sf.sp = s.sp ∧ GprsEq setupGprs s sf ∧ VregsEq vregs3 s sf) P) := by
  have hf104 := stage1_fetch base stage1_decode_0x104
  have hf108 := stage1_fetch base stage1_decode_0x108
  have hf10c := stage1_fetch base stage1_decode_0x10c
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
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, setupGprs, vregs3, lowTblVec, highTblVec, splat8,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  sym_block
  wp_step
  wp_done

/-- `base + 0x148#64` .. `base + 0x14c#64`, loop entered: `cmp x0, x1; b.hs .Ltail_check` falls through. -/
private theorem setup_test_loop (base : BitVec 64) (s : State) (P : SepProp) (a b : BitVec 64)
    (hpc : s.pc = base + 0x148#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = a) (hx1 : s.readReg64 .x1 = b) (hlt : a.ult b = true) :
    SepWP (stage1WordsProgram base) (base + 0x150#64) s P
      (sepPost (fun sf => sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq allVregs s sf) P) := by
  have hf148 := stage1_fetch base stage1_decode_0x148
  have hf14c := stage1_fetch base stage1_decode_0x14c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- `base + 0x148#64` .. `base + 0x14c#64`, no full block: `cmp x0, x1; b.hs .Ltail_check` is taken. -/
private theorem setup_test_exit (base : BitVec 64) (s : State) (P : SepProp) (a b : BitVec 64)
    (hpc : s.pc = base + 0x148#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = a) (hx1 : s.readReg64 .x1 = b) (hlt : a.ult b = false) :
    SepWP (stage1WordsProgram base) (base + 0x3cc#64) s P
      (sepPost (fun sf => sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq allVregs s sf) P) := by
  have hf148 := stage1_fetch base stage1_decode_0x148
  have hf14c := stage1_fetch base stage1_decode_0x14c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- Postcondition of the setup block. -/
def SetupPost (lutBase : BitVec 64) (s sf : State) : Prop :=
  LoopConsts lutBase sf ∧
  sf.readVReg128 12#5 = 0#128 ∧ sf.readVReg128 13#5 = 0#128 ∧
  sf.readVReg128 14#5 = splat32 0#32 ∧ sf.readVReg128 15#5 = splat32 32#32 ∧
  SetupFrame s sf

/-- `base + 0x64#64` .. `base + 0x144#64`: the whole constant construction, up to the loop-entry test. -/
private theorem setup_consts (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + 0x64#64) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base) (base + 0x148#64) s P
      (sepPost (SetupPost lutBase s) P) := by
  refine SepWP.seq (setup_blk1 base s P hpc hrun) ?_
  intro s1 P1 hpc1 hrun1 ⟨⟨a8, a9, asp, ag, av⟩, hent1⟩
  refine SepWP.weaken_pre hent1 ?_
  refine SepWP.seq (setup_blk2 base s1 P hpc1 hrun1) ?_
  intro s2 P2 hpc2 hrun2 ⟨⟨b10, b11, b12, b13, b14, b15, b24, bsp, bg, bv⟩, hent2⟩
  refine SepWP.weaken_pre hent2 ?_
  refine SepWP.mono (setup_blk3 base s2 P hpc2 hrun2) ?_
  intro s3 P3 _ _ ⟨⟨c25, c26, c27, c28, c29, c30, c31, csp, cg, cv⟩, hent3⟩
  have g := gprsEq_trans (gprsEq_trans ag bg) cg
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, c25, c26, c27, c28, c29, c30, c31, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, csp.trans (bsp.trans asp), g,
    vregsEq_trans (vregsEq_trans (vregsEq_sub av) (vregsEq_sub bv)) (vregsEq_sub cv)⟩, hent3⟩
  · exact (vkeep cv 8#5).trans ((vkeep bv 8#5).trans a8)
  · exact (vkeep cv 9#5).trans ((vkeep bv 9#5).trans a9)
  · exact (vkeep cv 10#5).trans b10
  · exact (vkeep cv 11#5).trans b11
  · exact (vkeep cv 24#5).trans b24
  · exact (gkeep g .x25).trans hx25
  · exact (gkeep g .x29).trans hx29
  · exact (gkeep g .x28).trans hx28
  · exact (gkeep g .x27).trans hx27
  · exact (gkeep g .x30).trans hx30
  · exact (gkeep g .x20).trans hx20
  · exact (vkeep cv 12#5).trans b12
  · exact (vkeep cv 13#5).trans b13
  · exact (vkeep cv 14#5).trans b14
  · exact (vkeep cv 15#5).trans b15

private theorem setupPost_of_test {lutBase : BitVec 64} {s t u : State}
    (h : SetupPost lutBase s t) (hsp : u.sp = t.sp) (hg : GprsEq allGprs t u)
    (hv : VregsEq allVregs t u) : SetupPost lutBase s u := by
  obtain ⟨hc, h12, h13, h14, h15, fsp, fg, fv⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (vkeep hv 12#5).trans h12, (vkeep hv 13#5).trans h13, (vkeep hv 14#5).trans h14,
    (vkeep hv 15#5).trans h15, hsp.trans fsp,
    gprsEq_trans fg (gprsEq_sub hg (by simp [allGprs, setupGprs])),
    vregsEq_trans fv (vregsEq_sub hv)⟩
  · exact (vkeep hv 8#5).trans hc.v8
  · exact (vkeep hv 9#5).trans hc.v9
  · exact (vkeep hv 10#5).trans hc.v10
  · exact (vkeep hv 11#5).trans hc.v11
  · exact (vkeep hv 24#5).trans hc.v24
  · exact (vkeep hv 25#5).trans hc.v25
  · exact (vkeep hv 26#5).trans hc.v26
  · exact (vkeep hv 27#5).trans hc.v27
  · exact (vkeep hv 28#5).trans hc.v28
  · exact (vkeep hv 29#5).trans hc.v29
  · exact (vkeep hv 30#5).trans hc.v30
  · exact (vkeep hv 31#5).trans hc.v31
  · exact (gkeep hg .x25).trans hc.x25
  · exact (gkeep hg .x29).trans hc.x29
  · exact (gkeep hg .x28).trans hc.x28
  · exact (gkeep hg .x27).trans hc.x27
  · exact (gkeep hg .x30).trans hc.x30
  · exact (gkeep hg .x20).trans hc.x20

/-- **Setup, loop entered** (`base + Stage1Labels.setup_consts` → `base + Stage1Labels.main_loop`, `x0 <u x1`). -/
theorem stage1_setup_loop_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.setup_consts) (hrun : s.status = .Running)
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
  refine SepWP.mono (setup_test_loop base sm P _ _ hpcm hrunm
    (gkeep hm.2.2.2.2.2.2.1 .x0) (gkeep hm.2.2.2.2.2.2.1 .x1) hlt) ?_
  intro sf Pf _ _ ⟨⟨fsp, fg, fv⟩, hentf⟩
  exact ⟨setupPost_of_test hm fsp fg fv, hentf⟩

/-- **Setup, no full block** (`base + Stage1Labels.setup_consts` → `base + Stage1Labels.tail_check`, `¬ x0 <u x1`). -/
theorem stage1_setup_exit_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.setup_consts) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check) s P
      (sepPost (SetupPost lutBase s) P) := by
  refine SepWP.seq (setup_consts base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29) ?_
  intro sm Pm hpcm hrunm ⟨hm, hent⟩
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (setup_test_exit base sm P _ _ hpcm hrunm
    (gkeep hm.2.2.2.2.2.2.1 .x0) (gkeep hm.2.2.2.2.2.2.1 .x1) hge) ?_
  intro sf Pf _ _ ⟨⟨fsp, fg, fv⟩, hentf⟩
  exact ⟨setupPost_of_test hm fsp fg fv, hentf⟩

/-- **A. Constant setup** (`base + Stage1Labels.setup_consts` → `base + Stage1Labels.main_loop` if `x0 <u x1`, else `base + Stage1Labels.tail_check`):
    the `movz/movk/fmov/ins/movi/dup` constant construction and `cmp x0, x1; b.hs .Ltail_check`.
    Establishes `LoopConsts`, `v12 = v13 = 0`, `v14 = splat32 0`, `v15 = splat32 32`; memory
    (`P`, arbitrary) is untouched; only `x9`, `x10`, flags, `v8..v15`, `v24..v31` are written. -/
theorem stage1_setup_spec (base : BitVec 64) (s : State) (P : SepProp) (lutBase : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.setup_consts) (hrun : s.status = .Running)
    (hx28 : s.readReg64 .x28 = lutBase) (hx27 : s.readReg64 .x27 = lutBase + 4096#64)
    (hx30 : s.readReg64 .x30 = lutBase + 8192#64) (hx20 : s.readReg64 .x20 = lutBase + 12288#64)
    (hx25 : s.readReg64 .x25 = 0x0303030303030303#64)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check) s P
      (sepPost (SetupPost lutBase s) P) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact stage1_setup_exit_spec base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29 hlt
  · exact stage1_setup_loop_spec base s P lutBase hpc hrun hx28 hx27 hx30 hx20 hx25 hx29 hlt

/-! ## B. Main-loop block load (`base + 0x150#64` .. `base + 0x154#64`) -/

theorem lane8_pack128 (l : List (BitVec 8)) (h : l.length = 16) (i : Fin 16) :
    lane8 (pack128 l) i = l[i.val]'(by omega) := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    rcases i with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;>
      simp only [lane8, pack128, List.getElem_cons_zero, List.getElem_cons_succ,
        Nat.reduceMul] <;>
      bv_decide

/-- Byte lane `i` of chunk `c` of a 64-byte block is byte `16 * c + i`. -/
theorem lane8_blockChunk (bs : List (BitVec 8)) (h : bs.length = 64) (c : Nat) (hc : c < 4)
    (i : Fin 16) : lane8 (blockChunk bs c) i = bs[16 * c + i.val]'(by omega) := by
  have hl : ((bs.drop (16 * c)).take 16).length = 16 := by simp; omega
  rw [blockChunk, lane8_pack128 _ hl]
  simp

/-- The block load in chunk form: `q0..q3` are the four little-endian 128-bit words of `bs`. -/
theorem stage1_load_block_chunks (base : BitVec 64) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = base + Stage1Labels.main_loop) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_block) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          sf.readVReg128 0#5 = blockChunk bs 0 ∧ sf.readVReg128 1#5 = blockChunk bs 1 ∧
          sf.readVReg128 2#5 = blockChunk bs 2 ∧ sf.readVReg128 3#5 = blockChunk bs 3 ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  change s.pc = base + 0x150#64 at hpc
  show SepWP _ (base + 0x158#64) _ _ _
  have hf150 := stage1_fetch base stage1_decode_0x150
  have hf154 := stage1_fetch base stage1_decode_0x154
  generalize stage1WordsProgram base = prog at *
  simp only [LoadFrame, GprsEq, VregsEq, loadGprs, loadVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [bytesAt_64_eq p bs hlen]
  sym_block
  wp_done

/-- **B. Block load** (`base + Stage1Labels.main_loop` → `base + Stage1Labels.process_block`):
    `ldp q0, q1, [x0], #32; ldp q2, q3, [x0], #32`. Byte lane `i` of `v[c]` is input byte
    `16 * c + i`; `x0` advances by 64; memory and every other register are unchanged. -/
theorem stage1_load_block_spec (base : BitVec 64) (s : State) (F : SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hpc : s.pc = base + Stage1Labels.main_loop) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = p) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_block) s (bytesAt p bs ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = p + 64#64 ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 0#5) i = bs[i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 1#5) i = bs[16 + i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 2#5) i = bs[32 + i.val]'(by omega)) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 3#5) i = bs[48 + i.val]'(by omega)) ∧
          LoadFrame s sf)
        (bytesAt p bs ∗ F)) := by
  refine SepWP.mono (stage1_load_block_chunks base s F p bs hlen hpc hrun hx0) ?_
  intro sf Pf _ _ ⟨⟨h0, c0, c1, c2, c3, hfr⟩, hent⟩
  refine ⟨⟨h0, ?_, ?_, ?_, ?_, hfr⟩, hent⟩
  · intro i; rw [c0, lane8_blockChunk bs hlen 0 (by omega)]; simp
  · intro i; rw [c1, lane8_blockChunk bs hlen 1 (by omega)]
  · intro i; rw [c2, lane8_blockChunk bs hlen 2 (by omega)]
  · intro i; rw [c3, lane8_blockChunk bs hlen 3 (by omega)]

/-- The block load preserves the loop-invariant constants. -/
theorem loopConsts_of_loadFrame {lutBase : BitVec 64} {s sf : State}
    (h : LoopConsts lutBase s) (hf : LoadFrame s sf) : LoopConsts lutBase sf := by
  obtain ⟨_, _, hg, hv⟩ := hf
  exact ⟨(vkeep hv 8#5).trans h.v8, (vkeep hv 9#5).trans h.v9, (vkeep hv 10#5).trans h.v10,
    (vkeep hv 11#5).trans h.v11, (vkeep hv 24#5).trans h.v24, (vkeep hv 25#5).trans h.v25,
    (vkeep hv 26#5).trans h.v26, (vkeep hv 27#5).trans h.v27, (vkeep hv 28#5).trans h.v28,
    (vkeep hv 29#5).trans h.v29, (vkeep hv 30#5).trans h.v30, (vkeep hv 31#5).trans h.v31,
    (gkeep hg .x25).trans h.x25, (gkeep hg .x29).trans h.x29, (gkeep hg .x28).trans h.x28,
    (gkeep hg .x27).trans h.x27, (gkeep hg .x30).trans h.x30, (gkeep hg .x20).trans h.x20⟩

/-! ## C. `.Lflatten_done` (`base + 0x3b8#64` .. `base + 0x3c8#64`) -/

theorem add4s_splat32 (a b : BitVec 32) : add4s (splat32 a) (splat32 b) = splat32 (a + b) := by
  apply eq_of_lane32_eq
  intro i
  rw [lane32_add4s, lane32_splat32, lane32_splat32, lane32_splat32]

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

/-- Postcondition of `.Lflatten_done`. -/
def DonePost (s sf : State) : Prop :=
  sf.readVReg128 14#5 = add4s (s.readVReg128 14#5) (splat32 64#32) ∧
  sf.readVReg128 15#5 = add4s (s.readVReg128 15#5) (splat32 64#32) ∧
  DoneFrame s sf

/-- **`.Lflatten_done`, back-edge taken** (`base + Stage1Labels.flatten_done` → `base + Stage1Labels.main_loop`, `x0 <u x1`). -/
theorem stage1_flatten_done_loop_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.flatten_done) (hrun : s.status = .Running)
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s P
      (sepPost (DonePost s) P) := by
  change s.pc = base + 0x3b8#64 at hpc
  show SepWP _ (base + 0x150#64) _ _ _
  have hf3b8 := stage1_fetch base stage1_decode_0x3b8
  have hf3bc := stage1_fetch base stage1_decode_0x3bc
  have hf3c0 := stage1_fetch base stage1_decode_0x3c0
  have hf3c4 := stage1_fetch base stage1_decode_0x3c4
  have hf3c8 := stage1_fetch base stage1_decode_0x3c8
  generalize stage1WordsProgram base = prog at *
  unfold DonePost DoneFrame
  rw [← bump64_eq, ← bump64_eq]
  unfold bump64
  simp only [GprsEq, VregsEq, allGprs, doneVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lflatten_done`, fall-through** (`base + Stage1Labels.flatten_done` → `base + Stage1Labels.tail_check`, `¬ x0 <u x1`). -/
theorem stage1_flatten_done_exit_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.flatten_done) (hrun : s.status = .Running)
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check) s P
      (sepPost (DonePost s) P) := by
  change s.pc = base + 0x3b8#64 at hpc
  show SepWP _ (base + 0x3cc#64) _ _ _
  have hf3b8 := stage1_fetch base stage1_decode_0x3b8
  have hf3bc := stage1_fetch base stage1_decode_0x3bc
  have hf3c0 := stage1_fetch base stage1_decode_0x3c0
  have hf3c4 := stage1_fetch base stage1_decode_0x3c4
  have hf3c8 := stage1_fetch base stage1_decode_0x3c8
  generalize stage1WordsProgram base = prog at *
  unfold DonePost DoneFrame
  rw [← bump64_eq, ← bump64_eq]
  unfold bump64
  simp only [GprsEq, VregsEq, allGprs, doneVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **C. `.Lflatten_done`** (`base + Stage1Labels.flatten_done` → `base + Stage1Labels.main_loop` if `x0 <u x1`, else `base + Stage1Labels.tail_check`):
    `movi v16.4s, #64; add v14.4s, v14.4s, v16.4s; add v15.4s, v15.4s, v16.4s; cmp x0, x1;
    b.lo .Lmain_loop`. Memory (`P`, arbitrary) is untouched; only `v14`, `v15`, `v16` and the
    flags are written. -/
theorem stage1_flatten_done_spec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.flatten_done) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check) s P
      (sepPost (DonePost s) P) := by
  cases hlt : (s.readReg64 .x0).ult (s.readReg64 .x1)
  · exact stage1_flatten_done_exit_spec base s P hpc hrun hlt
  · exact stage1_flatten_done_loop_spec base s P hpc hrun hlt

/-- `.Lflatten_done` preserves the loop-invariant constants. -/
theorem loopConsts_of_doneFrame {lutBase : BitVec 64} {s sf : State}
    (h : LoopConsts lutBase s) (hf : DoneFrame s sf) : LoopConsts lutBase sf := by
  obtain ⟨_, hg, hv⟩ := hf
  exact ⟨(vkeep hv 8#5).trans h.v8, (vkeep hv 9#5).trans h.v9, (vkeep hv 10#5).trans h.v10,
    (vkeep hv 11#5).trans h.v11, (vkeep hv 24#5).trans h.v24, (vkeep hv 25#5).trans h.v25,
    (vkeep hv 26#5).trans h.v26, (vkeep hv 27#5).trans h.v27, (vkeep hv 28#5).trans h.v28,
    (vkeep hv 29#5).trans h.v29, (vkeep hv 30#5).trans h.v30, (vkeep hv 31#5).trans h.v31,
    (gkeep hg .x25).trans h.x25, (gkeep hg .x29).trans h.x29, (gkeep hg .x28).trans h.x28,
    (gkeep hg .x27).trans h.x27, (gkeep hg .x30).trans h.x30, (gkeep hg .x20).trans h.x20⟩

/-- `.Lflatten_done` preserves the loop-invariant constants (from its postcondition). -/
theorem loopConsts_of_donePost {lutBase : BitVec 64} {s sf : State}
    (h : LoopConsts lutBase s) (hp : DonePost s sf) : LoopConsts lutBase sf :=
  loopConsts_of_doneFrame h hp.2.2

end SimdJson.Proofs.SetupLoopAsm
