import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Generated.Stage1Code
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1LoopDefs
import SimdJson.Proofs.Stage1Bytes

namespace SimdJson.Proofs.TailCopyAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Utf8State
open SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1
  [0x0 → 0x94, 0x3dc → 0x414, 0x904 → 0x93c, 0xe9c → 0xed4, 0x1140 → 0x1170, 0x12cc → 0x1334]

/-! ## Register-frame vocabulary -/

/-- `x18` (platform register) and the AAPCS64 callee-saved GPRs `x19..x30`. -/
def keptGprs : List Reg :=
  [.x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- `v8..v31`: every SIMD register the tail path must not disturb. -/
def keptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5,
   24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- GPRs untouched by `.Ltail_copy_*`: `x1`, `x2`, `x16`, `x18..x30`. -/
def loopKeptGprs : List Reg :=
  [.x1, .x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- GPRs preserved by the whole tail path: `x2` (output cursor), `x16` (ring index),
    `x18`, and `x19..x30` (including `x26`, since `tail_rem` now lives on the stack). -/
def tailKeptGprs : List Reg :=
  [.x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- Frame of `.Ltail_copy_*`: `sp`, `x1`, `x2`, `x16`, `x18..x30` and *all* SIMD registers are
    unchanged. -/
def TailCopyFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq loopKeptGprs s sf ∧ ∀ i, sf.readVReg128 i = s.readVReg128 i

/-- Frame of the tail path: `sp`, `tailKeptGprs` and `v8..v31` are unchanged. -/
def TailFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq tailKeptGprs s sf ∧ VregsEq keptVregs s sf

theorem TailFrame.trans {s t u : State} (h1 : TailFrame s t) (h2 : TailFrame t u) :
    TailFrame s u :=
  ⟨h2.1.trans h1.1, fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun i hi => (h2.2.2 i hi).trans (h1.2.2 i hi)⟩

theorem TailCopyFrame.refl (s : State) : TailCopyFrame s s :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem TailCopyFrame.trans {s t u : State} (h1 : TailCopyFrame s t) (h2 : TailCopyFrame t u) :
    TailCopyFrame s u :=
  ⟨h2.1.trans h1.1, fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun i => (h2.2.2 i).trans (h1.2.2 i)⟩

theorem TailCopyFrame.toTailFrame {s t : State} (h : TailCopyFrame s t) : TailFrame s t := by
  refine ⟨h.1, fun r hr => h.2.1 r ?_, fun i _ => h.2.2 i⟩
  revert r
  simp [tailKeptGprs, loopKeptGprs]

/-- `TailFrame` preserves `LoopState` across all 3 modes. -/
theorem loopState_of_tailFrame {m : Mode} {input : ByteArray}
    {lut out bmap spv x18v thresh : BitVec 64}
    {n : Nat} {arr : Nat → BitVec 32} {bm : Nat → BitVec 64} {r : Fin 4 → BitVec 64}
    {s sf : State}
    (h : LoopState m input lut out bmap spv x18v thresh n arr bm r s) (hf : TailFrame s sf) :
    LoopState m input lut out bmap spv x18v thresh n arr bm r sf := by
  obtain ⟨hsp, hg, hv⟩ := hf
  have gk : ∀ reg, reg ∈ tailKeptGprs → sf.readReg64 reg = s.readReg64 reg := hg
  have vk : ∀ i, i ∈ keptVregs → sf.readVReg128 i = s.readVReg128 i := hv
  refine
    { consts := h.consts.of_frame (fun reg hreg => hg reg (by revert reg; simp [commonConstGprs, tailKeptGprs]))
        (fun i hi => hv i (by revert i; decide))
      sp := hsp.trans h.sp
      x18 := (gk .x18 (by simp [tailKeptGprs])).trans h.x18
      threshLo := h.threshLo
      threshHi := h.threshHi
      escaped := (gk .x21 (by simp [tailKeptGprs])).trans h.escaped
      inString := (gk .x22 (by simp [tailKeptGprs])).trans h.inString
      prevWasScalar := (gk .x23 (by simp [tailKeptGprs])).trans h.prevWasScalar
      ring := by rw [gk .x16 (by simp [tailKeptGprs])]; exact h.ring
      x2 := (gk .x2 (by simp [tailKeptGprs])).trans h.x2
      written := h.written
      bmapWritten := h.bmapWritten
      mode := ?_ }
  cases m with
  | nobs =>
    obtain ⟨h11, h29, h30, h14, h15, h26, h19, hesc, h24, hu⟩ := h.mode
    refine ⟨(vk 11#5 (by decide)).trans h11, (vk 29#5 (by decide)).trans h29,
      (vk 30#5 (by decide)).trans h30, (vk 14#5 (by decide)).trans h14,
      (vk 15#5 (by decide)).trans h15, (gk .x26 (by simp [tailKeptGprs])).trans h26,
      (gk .x19 (by simp [tailKeptGprs])).trans h19, hesc,
      (gk .x24 (by simp [tailKeptGprs])).trans h24, ?_⟩
    rw [vk 12#5 (by decide), vk 13#5 (by decide)]; exact hu
  | utf8 =>
    obtain ⟨h11, h29, h26, h19, hesc, hu⟩ := h.mode
    refine ⟨(vk 11#5 (by decide)).trans h11, (vk 29#5 (by decide)).trans h29,
      (gk .x26 (by simp [tailKeptGprs])).trans h26, ?_, hesc, ?_⟩
    · rw [gk .x19 (by simp [tailKeptGprs])]; exact h19
    · rw [vk 12#5 (by decide), vk 13#5 (by decide), vk 30#5 (by decide)]; exact hu
  | bs =>
    obtain ⟨h11, h29, h30, h14, h15, h26, h19, hbs, hu, hsh⟩ := h.mode
    refine ⟨(vk 11#5 (by decide)).trans h11, (vk 29#5 (by decide)).trans h29,
      (vk 30#5 (by decide)).trans h30, (vk 14#5 (by decide)).trans h14,
      (vk 15#5 (by decide)).trans h15, (gk .x26 (by simp [tailKeptGprs])).trans h26, ?_, hbs, ?_,
      ?_⟩
    · rw [gk .x19 (by simp [tailKeptGprs])]; exact h19
    · rw [vk 12#5 (by decide), vk 13#5 (by decide), gk .x24 (by simp [tailKeptGprs])]
      exact hu
    · rw [gk .x24 (by simp [tailKeptGprs])]; exact hsh

/-! ## Generic `.Ltail_check_*` / `.Ltail_copy_*` machinery -/

/-- Sixteen ASCII spaces: the value `movi v0.16b, #0x20` leaves in `v0`. -/
def spaces128 : BitVec 128 := 0x20202020202020202020202020202020#128

theorem blockChunk_spaces_0 : blockChunk (List.replicate 64 0x20#8) 0 = spaces128 := by decide
theorem blockChunk_spaces_1 : blockChunk (List.replicate 64 0x20#8) 1 = spaces128 := by decide
theorem blockChunk_spaces_2 : blockChunk (List.replicate 64 0x20#8) 2 = spaces128 := by decide
theorem blockChunk_spaces_3 : blockChunk (List.replicate 64 0x20#8) 3 = spaces128 := by decide

theorem bytesAt_spaces (p : BitVec 64) :
    bytesAt p (List.replicate 64 0x20#8) =
      ((p ↦₁₂₈ spaces128) ∗ ((p + 16#64) ↦₁₂₈ spaces128) ∗
        ((p + 32#64) ↦₁₂₈ spaces128) ∗ ((p + 48#64) ↦₁₂₈ spaces128)) := by
  rw [bytesAt_64_eq p _ List.length_replicate, blockChunk_spaces_0, blockChunk_spaces_1,
    blockChunk_spaces_2, blockChunk_spaces_3]

/-- Pure loop invariant of `.Ltail_copy_*` with `m + 1` iterations still to run. -/
def TailCopyInv (s : State) (src dst : BitVec 64) (rem : Nat) (m : Nat) (st : State) : Prop :=
  m + 1 ≤ rem ∧
  st.readReg64 .x0 = src + BitVec.ofNat 64 (rem - (m + 1)) ∧
  st.readReg64 .x3 = dst + BitVec.ofNat 64 (rem - (m + 1)) ∧
  st.readReg64 .x4 = BitVec.ofNat 64 (m + 1) ∧
  TailCopyFrame s st

private theorem tail_copy_iter_back_gen (prog : Program) (pc_copy : BitVec 64)
    (st : State) (src dst n : BitVec 64) (i : Nat)
    (tail cur : List (BitVec 8)) (hi : i < tail.length) (hi' : i < cur.length)
    (hf0 : prog.fetch pc_copy = some (.ldr .W32 .B8 false .x5 (.PostIndex .x0 1#64)))
    (hf1 : prog.fetch (pc_copy + 4#64) = some (.str .B8 .x5 (.PostIndex .x3 1#64)))
    (hf2 : prog.fetch (pc_copy + 8#64) = some (.addSubImm .W64 .SUBS .x4 .x4 1#12 false))
    (hf3 : prog.fetch (pc_copy + 12#64) = some (.bCond .NE (-12#64)))
    (hpc : st.pc = pc_copy) (hrun : st.status = .Running)
    (hx0 : st.readReg64 .x0 = src + BitVec.ofNat 64 i)
    (hx3 : st.readReg64 .x3 = dst + BitVec.ofNat 64 i)
    (hx4 : st.readReg64 .x4 = n) (hn : n ≠ 1#64) :
    SepWP prog pc_copy st
      (bytesAt src tail ∗ bytesAt dst cur)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x4 = n - 1#64 ∧ TailCopyFrame st sf)
        (bytesAt src tail ∗ bytesAt dst (cur.set i (tail.getD i 0#8)))) := by
  simp only [TailCopyFrame, GprsEq, loopKeptGprs, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  rw [bytesAt_focus src tail i hi, bytesAt_focus dst cur i hi']
  sym_block
  rw [← bytesAt_set dst cur i _ hi']
  wp_done

private theorem tail_copy_iter_exit_gen (prog : Program) (pc_copy : BitVec 64)
    (st : State) (src dst : BitVec 64) (i : Nat)
    (tail cur : List (BitVec 8)) (hi : i < tail.length) (hi' : i < cur.length)
    (hf0 : prog.fetch pc_copy = some (.ldr .W32 .B8 false .x5 (.PostIndex .x0 1#64)))
    (hf1 : prog.fetch (pc_copy + 4#64) = some (.str .B8 .x5 (.PostIndex .x3 1#64)))
    (hf2 : prog.fetch (pc_copy + 8#64) = some (.addSubImm .W64 .SUBS .x4 .x4 1#12 false))
    (hf3 : prog.fetch (pc_copy + 12#64) = some (.bCond .NE (-12#64)))
    (hpc : st.pc = pc_copy) (hrun : st.status = .Running)
    (hx0 : st.readReg64 .x0 = src + BitVec.ofNat 64 i)
    (hx3 : st.readReg64 .x3 = dst + BitVec.ofNat 64 i)
    (hx4 : st.readReg64 .x4 = 1#64) :
    SepWP prog (pc_copy + 16#64) st
      (bytesAt src tail ∗ bytesAt dst cur)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x4 = 0#64 ∧ TailCopyFrame st sf)
        (bytesAt src tail ∗ bytesAt dst (cur.set i (tail.getD i 0#8)))) := by
  simp only [TailCopyFrame, GprsEq, loopKeptGprs, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  rw [bytesAt_focus src tail i hi, bytesAt_focus dst cur i hi']
  sym_block
  rw [← bytesAt_set dst cur i _ hi']
  wp_done

private theorem tail_copy_loop_gen (prog : Program) (pc_copy : BitVec 64)
    (s : State) (src dst : BitVec 64)
    (rem : Nat) (tail old : List (BitVec 8))
    (hf0 : prog.fetch pc_copy = some (.ldr .W32 .B8 false .x5 (.PostIndex .x0 1#64)))
    (hf1 : prog.fetch (pc_copy + 4#64) = some (.str .B8 .x5 (.PostIndex .x3 1#64)))
    (hf2 : prog.fetch (pc_copy + 8#64) = some (.addSubImm .W64 .SUBS .x4 .x4 1#12 false))
    (hf3 : prog.fetch (pc_copy + 12#64) = some (.bCond .NE (-12#64)))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hold : rem ≤ old.length)
    (hpc : s.pc = pc_copy) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hx3 : s.readReg64 .x3 = dst)
    (hx4 : s.readReg64 .x4 = BitVec.ofNat 64 rem) :
    SepWP prog (pc_copy + 16#64) s
      (bytesAt src tail ∗ bytesAt dst old)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 rem ∧
          sf.readReg64 .x4 = 0#64 ∧ TailCopyFrame s sf)
        (bytesAt src tail ∗ bytesAt dst (tail ++ old.drop rem))) := by
  refine SepWP.loop_measure_sep (head_pc := pc_copy) (m := rem - 1)
    (fun m _ => bytesAt src tail ∗
      bytesAt dst (tail.take (rem - (m + 1)) ++ old.drop (rem - (m + 1))))
    (TailCopyInv s src dst rem) hpc hrun ?_ ?_ ?_ ?_
  · have e : rem - (rem - 1 + 1) = 0 := by omega
    simp only [e, List.take_zero, List.drop_zero, List.nil_append]
    exact Entails.refl _
  · have e : rem - (rem - 1 + 1) = 0 := by omega
    have e' : rem - 1 + 1 = rem := by omega
    refine ⟨by omega, ?_, ?_, ?_, TailCopyFrame.refl s⟩
    · rw [e, hx0]; simp
    · rw [e, hx3]; simp
    · rw [e', hx4]
  · intro st hpc' hrun' ⟨hm, h0, h3, h4, hfr⟩
    have e : rem - (0 + 1) + 1 = rem := by omega
    refine SepWP.mono (tail_copy_iter_exit_gen prog pc_copy st src dst (rem - (0 + 1)) tail _
      (by omega) (by simp; omega) hf0 hf1 hf2 hf3 hpc' hrun' h0 h3 h4) ?_
    intro sf Pf _ _ ⟨⟨g0, g3, g4, gfr⟩, hent⟩
    rw [e] at g0 g3
    refine ⟨⟨g0, g3, g4, hfr.trans gfr⟩, ?_⟩
    rw [copy_set_step tail old _ (by omega) (by omega), e,
      List.take_of_length_le (Nat.le_of_eq htail)] at hent
    exact hent
  · intro m st hpc' hrun' ⟨hm, h0, h3, h4, hfr⟩
    right
    have e : rem - (m + 1 + 1) + 1 = rem - (m + 1) := by omega
    have hne : BitVec.ofNat 64 (m + 1 + 1) ≠ 1#64 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine SepWP.mono (tail_copy_iter_back_gen prog pc_copy st src dst _ (rem - (m + 1 + 1))
      tail _ (by omega) (by simp; omega) hf0 hf1 hf2 hf3 hpc' hrun' h0 h3 h4 hne) ?_
    intro sf Pf _ _ ⟨⟨g0, g3, g4, gfr⟩, hent⟩
    rw [e] at g0 g3
    refine ⟨⟨by omega, g0, g3, ?_, hfr.trans gfr⟩, ?_⟩
    · rw [g4]; bv_omega
    · rw [copy_set_step tail old _ (by omega) (by omega), e] at hent
      exact hent

private theorem tail_check_zero_gen (prog : Program) (pc_check pc_zero imm_cbz : BitVec 64)
    (s : State) (spv : BitVec 64)
    (hf0 : prog.fetch pc_check = some (.ldr .W64 .X64 false .x4 (.Offset .sp 288#64)))
    (hf1 : prog.fetch (pc_check + 4#64) = some (.cbz .W64 false .x4 imm_cbz))
    (hzero : pc_check + 4#64 + imm_cbz = pc_zero)
    (hpc : s.pc = pc_check) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP prog pc_zero s ((spv + 288#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x4 = 0#64 ∧ sf.sp = s.sp ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 ∧
          TailFrame s sf ∧ sf.pstate = s.pstate)
        ((spv + 288#64) ↦₆₄ 0#64)) := by
  simp only [TailFrame, GprsEq, VregsEq, tailKeptGprs, keptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_done

private theorem tail_setup_gen (prog : Program) (pc_check imm_cbz : BitVec 64)
    (s : State) (src spv n : BitVec 64) (tail : List (BitVec 8)) (c0 c1 c2 c3 : BitVec 128)
    (hf0 : prog.fetch pc_check = some (.ldr .W64 .X64 false .x4 (.Offset .sp 288#64)))
    (hf1 : prog.fetch (pc_check + 4#64) = some (.cbz .W64 false .x4 imm_cbz))
    (hf2 : prog.fetch (pc_check + 8#64) = some (.simdImmShift true false 0#4 1#3 0b11100#5 0#5 0#5))
    (hf3 : prog.fetch (pc_check + 12#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset .sp 64#64)))
    (hf4 : prog.fetch (pc_check + 16#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset .sp 96#64)))
    (hf5 : prog.fetch (pc_check + 20#64) = some (.addSubImm .W64 .ADD .x3 .sp 64#12 false))
    (hpc : s.pc = pc_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hn : n ≠ 0#64)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP prog (pc_check + 24#64) s
      (bytesAt src tail ∗ ((spv + 64#64) ↦₁₂₈ c0) ∗ ((spv + 64#64 + 16#64) ↦₁₂₈ c1) ∗
        ((spv + 64#64 + 32#64) ↦₁₂₈ c2) ∗ ((spv + 64#64 + 48#64) ↦₁₂₈ c3) ∗
        ((spv + 288#64) ↦₆₄ n))
      (sepPost (fun sf => sf.readReg64 .x0 = src ∧ sf.readReg64 .x3 = spv + 64#64 ∧
          sf.readReg64 .x4 = n ∧ TailFrame s sf)
        (bytesAt src tail ∗ ((spv + 64#64) ↦₁₂₈ spaces128) ∗
          ((spv + 64#64 + 16#64) ↦₁₂₈ spaces128) ∗
          ((spv + 64#64 + 32#64) ↦₁₂₈ spaces128) ∗
          ((spv + 64#64 + 48#64) ↦₁₂₈ spaces128) ∗ ((spv + 288#64) ↦₆₄ n))) := by
  simp only [TailFrame, GprsEq, VregsEq, tailKeptGprs, keptVregs, spaces128,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

private theorem tail_reload_gen (prog : Program) (pc_done pc_proc imm_b : BitVec 64)
    (st : State) (src spv n : BitVec 64) (tail : List (BitVec 8)) (c0 c1 c2 c3 : BitVec 128)
    (hf0 : prog.fetch pc_done = some (.str .X64 .xzr (.Offset .sp 288#64)))
    (hf1 : prog.fetch (pc_done + 4#64) = some (.moveWide .W64 .MOVZ .x1 0#16 0))
    (hf2 : prog.fetch (pc_done + 8#64) = some (.ldpSimd .Q128 0#5 1#5 (.Offset .sp 64#64)))
    (hf3 : prog.fetch (pc_done + 12#64) = some (.ldpSimd .Q128 2#5 3#5 (.Offset .sp 96#64)))
    (hf4 : prog.fetch (pc_done + 16#64) = some (.b imm_b))
    (hproc : pc_done + 16#64 + imm_b = pc_proc)
    (hpc : st.pc = pc_done) (hrun : st.status = .Running)
    (hsp : st.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP prog pc_proc st
      (bytesAt src tail ∗ ((spv + 64#64) ↦₁₂₈ c0) ∗ ((spv + 64#64 + 16#64) ↦₁₂₈ c1) ∗
        ((spv + 64#64 + 32#64) ↦₁₂₈ c2) ∗ ((spv + 64#64 + 48#64) ↦₁₂₈ c3) ∗
        ((spv + 288#64) ↦₆₄ n))
      (sepPost (fun sf => sf.readVReg128 0#5 = c0 ∧ sf.readVReg128 1#5 = c1 ∧
          sf.readVReg128 2#5 = c2 ∧ sf.readVReg128 3#5 = c3 ∧
          sf.readReg64 .x1 = 0#64 ∧ sf.readReg64 .x0 = st.readReg64 .x0 ∧ TailFrame st sf)
        (bytesAt src tail ∗ ((spv + 64#64) ↦₁₂₈ c0) ∗ ((spv + 64#64 + 16#64) ↦₁₂₈ c1) ∗
          ((spv + 64#64 + 32#64) ↦₁₂₈ c2) ∗ ((spv + 64#64 + 48#64) ↦₁₂₈ c3) ∗
          ((spv + 288#64) ↦₆₄ 0#64))) := by
  simp only [TailFrame, GprsEq, VregsEq, tailKeptGprs, keptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_step
  wp_done

private theorem tail_check_tail_gen (prog : Program) (pc_check pc_proc imm_cbz imm_b : BitVec 64)
    (s : State) (src spv : BitVec 64) (rem : Nat) (tail scratch : List (BitVec 8))
    (hf0 : prog.fetch pc_check = some (.ldr .W64 .X64 false .x4 (.Offset .sp 288#64)))
    (hf1 : prog.fetch (pc_check + 4#64) = some (.cbz .W64 false .x4 imm_cbz))
    (hf2 : prog.fetch (pc_check + 8#64) = some (.simdImmShift true false 0#4 1#3 0b11100#5 0#5 0#5))
    (hf3 : prog.fetch (pc_check + 12#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset .sp 64#64)))
    (hf4 : prog.fetch (pc_check + 16#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset .sp 96#64)))
    (hf5 : prog.fetch (pc_check + 20#64) = some (.addSubImm .W64 .ADD .x3 .sp 64#12 false))
    (hf6 : prog.fetch (pc_check + 24#64) = some (.ldr .W32 .B8 false .x5 (.PostIndex .x0 1#64)))
    (hf7 : prog.fetch (pc_check + 24#64 + 4#64) = some (.str .B8 .x5 (.PostIndex .x3 1#64)))
    (hf8 : prog.fetch (pc_check + 24#64 + 8#64) = some (.addSubImm .W64 .SUBS .x4 .x4 1#12 false))
    (hf9 : prog.fetch (pc_check + 24#64 + 12#64) = some (.bCond .NE (-12#64)))
    (hf10 : prog.fetch (pc_check + 24#64 + 16#64) = some (.str .X64 .xzr (.Offset .sp 288#64)))
    (hf11 : prog.fetch (pc_check + 24#64 + 16#64 + 4#64) = some (.moveWide .W64 .MOVZ .x1 0#16 0))
    (hf12 : prog.fetch (pc_check + 24#64 + 16#64 + 8#64) = some (.ldpSimd .Q128 0#5 1#5 (.Offset .sp 64#64)))
    (hf13 : prog.fetch (pc_check + 24#64 + 16#64 + 12#64) = some (.ldpSimd .Q128 2#5 3#5 (.Offset .sp 96#64)))
    (hf14 : prog.fetch (pc_check + 24#64 + 16#64 + 16#64) = some (.b imm_b))
    (hproc : pc_check + 24#64 + 16#64 + 16#64 + imm_b = pc_proc)
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hpc : s.pc = pc_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP prog pc_proc s
      (bytesAt src tail ∗ bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem))
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
          sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
          sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
          sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
          sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          TailFrame s sf)
        (bytesAt src tail ∗ bytesAt (spv + 64#64) (padBlock tail) ∗ ((spv + 288#64) ↦₆₄ 0#64))) := by
  have hne : BitVec.ofNat 64 rem ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hpl : (padBlock tail).length = 64 := padBlock_length tail (by omega)
  have epad : tail ++ (List.replicate 64 0x20#8).drop rem = padBlock tail := by
    simp only [padBlock, htail, List.drop_replicate]
  rw [bytesAt_64_eq (spv + 64#64) scratch hscr, bytesAt_64_eq (spv + 64#64) (padBlock tail) hpl]
  have hsetup := tail_setup_gen prog pc_check imm_cbz s src spv (BitVec.ofNat 64 rem) tail
    (blockChunk scratch 0) (blockChunk scratch 1) (blockChunk scratch 2) (blockChunk scratch 3)
    hf0 hf1 hf2 hf3 hf4 hf5 hpc hrun hx0 hne hsp halign
  refine SepWP.seq (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) hsetup) ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, m3, m4, mfr⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  have hsp_eq : (bytesAt src tail ∗ ((spv + 64#64) ↦₁₂₈ spaces128) ∗
      ((spv + 64#64 + 16#64) ↦₁₂₈ spaces128) ∗ ((spv + 64#64 + 32#64) ↦₁₂₈ spaces128) ∗
      ((spv + 64#64 + 48#64) ↦₁₂₈ spaces128) ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem)) =
      ((bytesAt src tail ∗ bytesAt (spv + 64#64) (List.replicate 64 0x20#8)) ∗
        ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem)) := by
    rw [bytesAt_spaces (spv + 64#64)]; ac_rfl
  rw [hsp_eq]
  have hcopy := SepWP.frame_sepPost (F := (spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem)
    (tail_copy_loop_gen prog (pc_check + 24#64) sm src (spv + 64#64) rem tail
      (List.replicate 64 0x20#8)
      hf6 hf7 hf8 hf9 hrem1 hrem htail (by rw [List.length_replicate]; omega) hpcm hrunm m0 m3 m4)
  refine SepWP.seq hcopy ?_
  intro sl Pl hpcl hrunl ⟨⟨l0, l3, l4, lfr⟩, hentl⟩
  refine SepWP.weaken_pre hentl ?_
  rw [epad, bytesAt_64_eq (spv + 64#64) (padBlock tail) hpl]
  have hrel := tail_reload_gen prog (pc_check + 24#64 + 16#64) pc_proc imm_b sl src spv
    (BitVec.ofNat 64 rem) tail (blockChunk (padBlock tail) 0) (blockChunk (padBlock tail) 1)
    (blockChunk (padBlock tail) 2) (blockChunk (padBlock tail) 3) hf10 hf11 hf12 hf13 hf14 hproc hpcl hrunl
    (lfr.1.trans (mfr.1.trans hsp)) halign
  refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) hrel) ?_
  intro sf Pf _ _ ⟨⟨f0, f1, f2, f3, f1', fx0, ffr⟩, hentf⟩
  refine ⟨⟨f0, f1, f2, f3, f1', fx0.trans l0, (mfr.trans lfr.toTailFrame).trans ffr⟩, ?_⟩
  exact Entails.trans hentf (Entails.of_eq (by ac_rfl))

/-! ## All 3 Tail-Check + Tail-Copy Blocks -/

/-- **`.Ltail_check_nobs`, no tail** (`0x3cc` → `0x1068` `.Ldrain_ring`, `[sp + 0x120] = 0`). -/
theorem tail_check_nobs_zero_spec (base : BitVec 64) (s : State) (spv : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_nobs) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring) s ((spv + 288#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x4 = 0#64 ∧ sf.sp = s.sp ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 ∧
          TailFrame s sf ∧ sf.pstate = s.pstate)
        ((spv + 288#64) ↦₆₄ 0#64)) := by
  refine tail_check_zero_gen (stage1WordsProgram base) (base + 0x3dc#64) (base + 0x1174#64)
    0xd94#64 s spv ?_ ?_ (by bv_omega) hpc hrun hsp halign
  · exact stage1_fetch base stage1_decode_0x3dc
  · rw [show base + 0x3dc#64 + 4#64 = base + 0x3e0#64 by bv_omega]
    exact stage1_fetch base stage1_decode_0x3e0

/-- **`.Ltail_check_nobs`, tail path** (`0x3dc` → `0x1a8` `.Lprocess_nobs`, `1 ≤ rem ≤ 63`). -/
theorem tail_check_nobs_tail_spec (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_nobs) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_nobs) s
      (bytesAt src tail ∗ bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem))
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
          sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
          sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
          sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
          sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          TailFrame s sf)
        (bytesAt src tail ∗ bytesAt (spv + 64#64) (padBlock tail) ∗ ((spv + 288#64) ↦₆₄ 0#64))) := by
  refine tail_check_tail_gen (stage1WordsProgram base) (base + 0x3dc#64) (base + 0x1a8#64)
    0xd94#64 (-0x26c#64) s src spv rem tail scratch
    (stage1_fetch base stage1_decode_0x3dc)
    (by rw [show base + 0x3dc#64 + 4#64 = base + 0x3e0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3e0)
    (by rw [show base + 0x3dc#64 + 8#64 = base + 0x3e4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3e4)
    (by rw [show base + 0x3dc#64 + 12#64 = base + 0x3e8#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3e8)
    (by rw [show base + 0x3dc#64 + 16#64 = base + 0x3ec#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3ec)
    (by rw [show base + 0x3dc#64 + 20#64 = base + 0x3f0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3f0)
    (by rw [show base + 0x3dc#64 + 24#64 = base + 0x3f4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3f4)
    (by rw [show base + 0x3dc#64 + 24#64 + 4#64 = base + 0x3f8#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3f8)
    (by rw [show base + 0x3dc#64 + 24#64 + 8#64 = base + 0x3fc#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x3fc)
    (by rw [show base + 0x3dc#64 + 24#64 + 12#64 = base + 0x400#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x400)
    (by rw [show base + 0x3dc#64 + 24#64 + 16#64 = base + 0x404#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x404)
    (by rw [show base + 0x3dc#64 + 24#64 + 16#64 + 4#64 = base + 0x408#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x408)
    (by rw [show base + 0x3dc#64 + 24#64 + 16#64 + 8#64 = base + 0x40c#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x40c)
    (by rw [show base + 0x3dc#64 + 24#64 + 16#64 + 12#64 = base + 0x410#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x410)
    (by rw [show base + 0x3dc#64 + 24#64 + 16#64 + 16#64 = base + 0x414#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x414)
    (by bv_omega) hrem1 hrem htail hscr hpc hrun hx0 hsp halign

/-- **`.Ltail_check_utf8`, no tail** (`0x904` → `0x1140` `.Ldrain_ring_sync`, `[sp + 0x120] = 0`). -/
theorem tail_check_utf8_zero_spec (base : BitVec 64) (s : State) (spv : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_utf8) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring_sync) s ((spv + 288#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x4 = 0#64 ∧ sf.sp = s.sp ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 ∧
          TailFrame s sf ∧ sf.pstate = s.pstate)
        ((spv + 288#64) ↦₆₄ 0#64)) := by
  refine tail_check_zero_gen (stage1WordsProgram base) (base + 0x904#64) (base + 0x1140#64)
    0x838#64 s spv ?_ ?_ (by bv_omega) hpc hrun hsp halign
  · exact stage1_fetch base stage1_decode_0x904
  · rw [show base + 0x904#64 + 4#64 = base + 0x908#64 by bv_omega]
    exact stage1_fetch base stage1_decode_0x908

/-- **`.Ltail_check_utf8`, tail path** (`0x904` → `0x5e8` `.Lprocess_utf8_nobs`, `1 ≤ rem ≤ 63`). -/
theorem tail_check_utf8_tail_spec (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_utf8) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_utf8_nobs) s
      (bytesAt src tail ∗ bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem))
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
          sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
          sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
          sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
          sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          TailFrame s sf)
        (bytesAt src tail ∗ bytesAt (spv + 64#64) (padBlock tail) ∗ ((spv + 288#64) ↦₆₄ 0#64))) := by
  refine tail_check_tail_gen (stage1WordsProgram base) (base + 0x904#64) (base + 0x5e8#64)
    0x838#64 (-0x354#64) s src spv rem tail scratch
    (stage1_fetch base stage1_decode_0x904)
    (by rw [show base + 0x904#64 + 4#64 = base + 0x908#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x908)
    (by rw [show base + 0x904#64 + 8#64 = base + 0x90c#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x90c)
    (by rw [show base + 0x904#64 + 12#64 = base + 0x910#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x910)
    (by rw [show base + 0x904#64 + 16#64 = base + 0x914#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x914)
    (by rw [show base + 0x904#64 + 20#64 = base + 0x918#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x918)
    (by rw [show base + 0x904#64 + 24#64 = base + 0x91c#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x91c)
    (by rw [show base + 0x904#64 + 24#64 + 4#64 = base + 0x920#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x920)
    (by rw [show base + 0x904#64 + 24#64 + 8#64 = base + 0x924#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x924)
    (by rw [show base + 0x904#64 + 24#64 + 12#64 = base + 0x928#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x928)
    (by rw [show base + 0x904#64 + 24#64 + 16#64 = base + 0x92c#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x92c)
    (by rw [show base + 0x904#64 + 24#64 + 16#64 + 4#64 = base + 0x930#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x930)
    (by rw [show base + 0x904#64 + 24#64 + 16#64 + 8#64 = base + 0x934#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x934)
    (by rw [show base + 0x904#64 + 24#64 + 16#64 + 12#64 = base + 0x938#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x938)
    (by rw [show base + 0x904#64 + 24#64 + 16#64 + 16#64 = base + 0x93c#64 by bv_omega]; exact stage1_fetch base stage1_decode_0x93c)
    (by bv_omega) hrem1 hrem htail hscr hpc hrun hx0 hsp halign

/-- **`.Ltail_check_bs`, no tail** (`0xe9c` → `0x1174` `.Ldrain_ring`, `[sp + 0x120] = 0`). -/
theorem tail_check_bs_zero_spec (base : BitVec 64) (s : State) (spv : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_bs) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring) s ((spv + 288#64) ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x4 = 0#64 ∧ sf.sp = s.sp ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 ∧
          TailFrame s sf ∧ sf.pstate = s.pstate)
        ((spv + 288#64) ↦₆₄ 0#64)) := by
  refine tail_check_zero_gen (stage1WordsProgram base) (base + 0xe9c#64) (base + 0x1174#64)
    0x2d4#64 s spv ?_ ?_ (by bv_omega) hpc hrun hsp halign
  · exact stage1_fetch base stage1_decode_0xe9c
  · rw [show base + 0xe9c#64 + 4#64 = base + 0xea0#64 by bv_omega]
    exact stage1_fetch base stage1_decode_0xea0

/-- **`.Ltail_check_bs`, tail path** (`0xe9c` → `0xbe8` `.Lprocess_bs`, `1 ≤ rem ≤ 63`). -/
theorem tail_check_bs_tail_spec (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check_bs) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_bs) s
      (bytesAt src tail ∗ bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem))
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
          sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
          sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
          sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
          sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          TailFrame s sf)
        (bytesAt src tail ∗ bytesAt (spv + 64#64) (padBlock tail) ∗ ((spv + 288#64) ↦₆₄ 0#64))) := by
  refine tail_check_tail_gen (stage1WordsProgram base) (base + 0xe9c#64) (base + 0xbe8#64)
    0x2d4#64 (-0x2ec#64) s src spv rem tail scratch
    (stage1_fetch base stage1_decode_0xe9c)
    (by rw [show base + 0xe9c#64 + 4#64 = base + 0xea0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xea0)
    (by rw [show base + 0xe9c#64 + 8#64 = base + 0xea4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xea4)
    (by rw [show base + 0xe9c#64 + 12#64 = base + 0xea8#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xea8)
    (by rw [show base + 0xe9c#64 + 16#64 = base + 0xeac#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xeac)
    (by rw [show base + 0xe9c#64 + 20#64 = base + 0xeb0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xeb0)
    (by rw [show base + 0xe9c#64 + 24#64 = base + 0xeb4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xeb4)
    (by rw [show base + 0xe9c#64 + 24#64 + 4#64 = base + 0xeb8#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xeb8)
    (by rw [show base + 0xe9c#64 + 24#64 + 8#64 = base + 0xebc#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xebc)
    (by rw [show base + 0xe9c#64 + 24#64 + 12#64 = base + 0xec0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xec0)
    (by rw [show base + 0xe9c#64 + 24#64 + 16#64 = base + 0xec4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xec4)
    (by rw [show base + 0xe9c#64 + 24#64 + 16#64 + 4#64 = base + 0xec8#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xec8)
    (by rw [show base + 0xe9c#64 + 24#64 + 16#64 + 8#64 = base + 0xecc#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xecc)
    (by rw [show base + 0xe9c#64 + 24#64 + 16#64 + 12#64 = base + 0xed0#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xed0)
    (by rw [show base + 0xe9c#64 + 24#64 + 16#64 + 16#64 = base + 0xed4#64 by bv_omega]; exact stage1_fetch base stage1_decode_0xed4)
    (by bv_omega) hrem1 hrem htail hscr hpc hrun hx0 hsp halign

/-- Unified mode-indexed tail-check (non-zero path, `1 ≤ rem ≤ 63`) establishing `RawBlockVecs`
    for `bytes` agreeing with `padBlock tail`. -/
theorem tail_check_tail_spec (m : Mode) (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8)) (bytes : Fin 64 → UInt8)
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hb : ∀ j (hj : j < 64), (padBlock tail)[j]'(by rw [padBlock_length _ (by omega)]; exact hj) =
      (bytes ⟨j, hj⟩).toBitVec)
    (hpc : s.pc = tailCheckPC base m) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (processPC base m) s
      (bytesAt src tail ∗ bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 rem))
      (sepPost (fun sf =>
          RawBlockVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
            (sf.readVReg128 2#5) (sf.readVReg128 3#5) ∧
          sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          TailFrame s sf)
        (bytesAt src tail ∗ bytesAt (spv + 64#64) (padBlock tail) ∗ ((spv + 288#64) ↦₆₄ 0#64))) := by
  have hpl : (padBlock tail).length = 64 := padBlock_length tail (by omega)
  cases m with
  | nobs =>
    refine SepWP.mono (tail_check_nobs_tail_spec base s src spv rem tail scratch
      hrem1 hrem htail hscr hpc hrun hx0 hsp halign) ?_
    intro sf Pf _ _ ⟨⟨c0, c1, c2, c3, h1, h0, hfr⟩, hent⟩
    exact ⟨⟨rawBlockVecs_of_chunks hpl hb c0 c1 c2 c3, h1, h0, hfr⟩, hent⟩
  | utf8 =>
    refine SepWP.mono (tail_check_utf8_tail_spec base s src spv rem tail scratch
      hrem1 hrem htail hscr hpc hrun hx0 hsp halign) ?_
    intro sf Pf _ _ ⟨⟨c0, c1, c2, c3, h1, h0, hfr⟩, hent⟩
    exact ⟨⟨rawBlockVecs_of_chunks hpl hb c0 c1 c2 c3, h1, h0, hfr⟩, hent⟩
  | bs =>
    refine SepWP.mono (tail_check_bs_tail_spec base s src spv rem tail scratch
      hrem1 hrem htail hscr hpc hrun hx0 hsp halign) ?_
    intro sf Pf _ _ ⟨⟨c0, c1, c2, c3, h1, h0, hfr⟩, hent⟩
    exact ⟨⟨rawBlockVecs_of_chunks hpl hb c0 c1 c2 c3, h1, h0, hfr⟩, hent⟩

/-! ## Callee-saved frame -/

/-- Values of the callee-saved registers `x19..x30` and `d8..d15` (low halves of `v8..v15`). -/
structure CalleeSaved where
  x19 : BitVec 64
  x20 : BitVec 64
  x21 : BitVec 64
  x22 : BitVec 64
  x23 : BitVec 64
  x24 : BitVec 64
  x25 : BitVec 64
  x26 : BitVec 64
  x27 : BitVec 64
  x28 : BitVec 64
  x29 : BitVec 64
  x30 : BitVec 64
  d8 : BitVec 64
  d9 : BitVec 64
  d10 : BitVec 64
  d11 : BitVec 64
  d12 : BitVec 64
  d13 : BitVec 64
  d14 : BitVec 64
  d15 : BitVec 64

/-- The callee-saved register values of state `s`. -/
def CalleeSaved.ofState (s : State) : CalleeSaved where
  x19 := s.readReg64 .x19
  x20 := s.readReg64 .x20
  x21 := s.readReg64 .x21
  x22 := s.readReg64 .x22
  x23 := s.readReg64 .x23
  x24 := s.readReg64 .x24
  x25 := s.readReg64 .x25
  x26 := s.readReg64 .x26
  x27 := s.readReg64 .x27
  x28 := s.readReg64 .x28
  x29 := s.readReg64 .x29
  x30 := s.readReg64 .x30
  d8 := s.readVReg64 8#5
  d9 := s.readVReg64 9#5
  d10 := s.readVReg64 10#5
  d11 := s.readVReg64 11#5
  d12 := s.readVReg64 12#5
  d13 := s.readVReg64 13#5
  d14 := s.readVReg64 14#5
  d15 := s.readVReg64 15#5

/-- The AAPCS64 callee-saved registers hold the values recorded in `c`: `x19..x30` exactly and
    `d8..d15` (the low halves of `v8..v15`; the high halves are zeroed by `ldp d`). -/
def calleeSavedPreserved (c : CalleeSaved) (sf : State) : Prop :=
  sf.readReg64 .x19 = c.x19 ∧
  sf.readReg64 .x20 = c.x20 ∧
  sf.readReg64 .x21 = c.x21 ∧
  sf.readReg64 .x22 = c.x22 ∧
  sf.readReg64 .x23 = c.x23 ∧
  sf.readReg64 .x24 = c.x24 ∧
  sf.readReg64 .x25 = c.x25 ∧
  sf.readReg64 .x26 = c.x26 ∧
  sf.readReg64 .x27 = c.x27 ∧
  sf.readReg64 .x28 = c.x28 ∧
  sf.readReg64 .x29 = c.x29 ∧
  sf.readReg64 .x30 = c.x30 ∧
  sf.readVReg128 8#5 = c.d8.zeroExtend 128 ∧
  sf.readVReg128 9#5 = c.d9.zeroExtend 128 ∧
  sf.readVReg128 10#5 = c.d10.zeroExtend 128 ∧
  sf.readVReg128 11#5 = c.d11.zeroExtend 128 ∧
  sf.readVReg128 12#5 = c.d12.zeroExtend 128 ∧
  sf.readVReg128 13#5 = c.d13.zeroExtend 128 ∧
  sf.readVReg128 14#5 = c.d14.zeroExtend 128 ∧
  sf.readVReg128 15#5 = c.d15.zeroExtend 128

/-- The 20 callee-save slots `[spv + 128, spv + 288)` (`+0x80..+0x118`) of the 304-byte frame
    whose base (`sp` after `sub sp, sp, #0x130`) is `spv`. -/
def frameSlots (spv : BitVec 64) (c : CalleeSaved) : SepProp :=
  ((spv + 128#64) ↦₆₄ c.x19) ∗ ((spv + 136#64) ↦₆₄ c.x20) ∗
  ((spv + 144#64) ↦₆₄ c.x21) ∗ ((spv + 152#64) ↦₆₄ c.x22) ∗
  ((spv + 160#64) ↦₆₄ c.x23) ∗ ((spv + 168#64) ↦₆₄ c.x24) ∗
  ((spv + 176#64) ↦₆₄ c.x25) ∗ ((spv + 184#64) ↦₆₄ c.x26) ∗
  ((spv + 192#64) ↦₆₄ c.d8) ∗ ((spv + 200#64) ↦₆₄ c.d9) ∗
  ((spv + 208#64) ↦₆₄ c.d10) ∗ ((spv + 216#64) ↦₆₄ c.d11) ∗
  ((spv + 224#64) ↦₆₄ c.d12) ∗ ((spv + 232#64) ↦₆₄ c.d13) ∗
  ((spv + 240#64) ↦₆₄ c.d14) ∗ ((spv + 248#64) ↦₆₄ c.d15) ∗
  ((spv + 256#64) ↦₆₄ c.x27) ∗ ((spv + 264#64) ↦₆₄ c.x28) ∗
  ((spv + 272#64) ↦₆₄ c.x29) ∗ ((spv + 280#64) ↦₆₄ c.x30)

/-! ## Prologue (`0x0` .. `0x94`) -/

/-- **Prologue, zero-length path** (`0x0` → `0x1320` `.Lret_zero`, `len = 0`):
    `sub sp, sp, #0x130`, saves callee-saved registers into `frameSlots (spi - 304#64)`,
    initializes `s1xStack` slots `[sp+32..56]` and `[extra+8] = -1`,
    and branches to `.Lret_zero` via `cbz x1, .Lret_zero`. -/
theorem stage1_prologue_save_zero_spec (base : BitVec 64) (s : State)
    (spi buf extra bmap bsStartOld s32Old s40Old s48Old s56Old s296Old : BitVec 64)
    (old : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = 0#64)
    (hx4 : s.readReg64 .x4 = extra) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.ret_zero) s
      (frameSlots (spi - 304#64) old ∗
        s1xStack (spi - 304#64) s32Old s40Old s48Old s56Old s296Old ∗
        extraMem extra bmap bsStartOld)
      (sepPost (fun sf =>
          sf.sp = spi - 304#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18)
        (frameSlots (spi - 304#64) (CalleeSaved.ofState s) ∗
          s1xStack (spi - 304#64) bmap extra 2#64 buf s296Old ∗
          extraMem extra bmap (-1 : BitVec 64))) := by
  change s.pc = base + 0x0#64 at hpc
  show SepWP _ (base + 0x1320#64) _ _ _
  have hf00 := stage1_fetch base stage1_decode_0x0
  have hf04 := stage1_fetch base stage1_decode_0x4
  have hf08 := stage1_fetch base stage1_decode_0x8
  have hf0c := stage1_fetch base stage1_decode_0xc
  have hf10 := stage1_fetch base stage1_decode_0x10
  have hf14 := stage1_fetch base stage1_decode_0x14
  have hf18 := stage1_fetch base stage1_decode_0x18
  have hf1c := stage1_fetch base stage1_decode_0x1c
  have hf20 := stage1_fetch base stage1_decode_0x20
  have hf24 := stage1_fetch base stage1_decode_0x24
  have hf28 := stage1_fetch base stage1_decode_0x28
  have hf2c := stage1_fetch base stage1_decode_0x2c
  have hf30 := stage1_fetch base stage1_decode_0x30
  have hf34 := stage1_fetch base stage1_decode_0x34
  have hf38 := stage1_fetch base stage1_decode_0x38
  have hf3c := stage1_fetch base stage1_decode_0x3c
  have hf40 := stage1_fetch base stage1_decode_0x40
  have hf44 := stage1_fetch base stage1_decode_0x44
  generalize stage1WordsProgram base = prog at *
  have hm1 : (-1 : BitVec 64) = 0xffffffffffffffff#64 := by decide
  rw [hm1]
  simp only [frameSlots, s1xStack, extraMem, CalleeSaved.ofState, State.readVReg64]
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **Prologue, non-zero path** (`0x0` → `0x98`, `len ≠ 0`):
    allocates the 304-byte frame, saves callee-saved registers into `[sp + 0x80..0x118]`,
    initializes `s1xStack` (`bmap`, `extra`, `thresh=2`, `stayStart=buf`, `out`), `[extra+8] = -1`,
    LUT pointers, carries, SWAR constants, `tail_rem` at `[sp + 0x120]`, `x19 = 0`, `x26 = bmap`,
    zeroes the 4-slot ring at `[sp + 0..32)`, sets `x16 = 0`, and computes
    `x1 = buf + (len & ~63)`. -/
theorem stage1_prologue_save_spec (base : BitVec 64) (s : State)
    (spi buf len out lut extra bmap bsStartOld s32Old s40Old s48Old s56Old s296Old remOld : BitVec 64)
    (rOld : Fin 4 → BitVec 64) (old : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = len) (hlen : len ≠ 0#64)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut)
    (hx4 : s.readReg64 .x4 = extra) :
    SepWP (stage1WordsProgram base) (base + 0x98#64) s
      (ringMem (spi - 304#64) rOld ∗ frameSlots (spi - 304#64) old ∗
        s1xStack (spi - 304#64) s32Old s40Old s48Old s56Old s296Old ∗
        extraMem extra bmap bsStartOld ∗
        ((spi - 304#64 + 288#64) ↦₆₄ remOld))
      (sepPost (fun sf =>
          sf.sp = spi - 304#64 ∧
          sf.readReg64 .x0 = buf ∧
          sf.readReg64 .x1 = buf + (len &&& ~~~63#64) ∧
          sf.readReg64 .x2 = out ∧
          sf.readReg64 .x3 = lut ∧
          sf.readReg64 .x4 = len &&& ~~~63#64 ∧
          sf.readReg64 .x16 = 0#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          sf.readReg64 .x19 = 0#64 ∧
          sf.readReg64 .x20 = lut + 12288#64 ∧
          sf.readReg64 .x21 = 0#64 ∧
          sf.readReg64 .x22 = 0#64 ∧
          sf.readReg64 .x23 = 0#64 ∧
          sf.readReg64 .x24 = 0#64 ∧
          sf.readReg64 .x25 = 0x0303030303030303#64 ∧
          sf.readReg64 .x26 = bmap ∧
          sf.readReg64 .x27 = lut + 4096#64 ∧
          sf.readReg64 .x28 = lut ∧
          sf.readReg64 .x29 = 0x0101010101010101#64 ∧
          sf.readReg64 .x30 = lut + 8192#64 ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i))
        (ringMem (spi - 304#64) ringZero ∗
          frameSlots (spi - 304#64) (CalleeSaved.ofState s) ∗
          s1xStack (spi - 304#64) bmap extra 2#64 buf out ∗
          extraMem extra bmap (-1 : BitVec 64) ∗
          ((spi - 304#64 + 288#64) ↦₆₄ (len &&& 63#64)))) := by
  change s.pc = base + 0x0#64 at hpc
  have hf00 := stage1_fetch base stage1_decode_0x0
  have hf04 := stage1_fetch base stage1_decode_0x4
  have hf08 := stage1_fetch base stage1_decode_0x8
  have hf0c := stage1_fetch base stage1_decode_0xc
  have hf10 := stage1_fetch base stage1_decode_0x10
  have hf14 := stage1_fetch base stage1_decode_0x14
  have hf18 := stage1_fetch base stage1_decode_0x18
  have hf1c := stage1_fetch base stage1_decode_0x1c
  have hf20 := stage1_fetch base stage1_decode_0x20
  have hf24 := stage1_fetch base stage1_decode_0x24
  have hf28 := stage1_fetch base stage1_decode_0x28
  have hf2c := stage1_fetch base stage1_decode_0x2c
  have hf30 := stage1_fetch base stage1_decode_0x30
  have hf34 := stage1_fetch base stage1_decode_0x34
  have hf38 := stage1_fetch base stage1_decode_0x38
  have hf3c := stage1_fetch base stage1_decode_0x3c
  have hf40 := stage1_fetch base stage1_decode_0x40
  have hf44 := stage1_fetch base stage1_decode_0x44
  have hf48 := stage1_fetch base stage1_decode_0x48
  have hf4c := stage1_fetch base stage1_decode_0x4c
  have hf50 := stage1_fetch base stage1_decode_0x50
  have hf54 := stage1_fetch base stage1_decode_0x54
  have hf58 := stage1_fetch base stage1_decode_0x58
  have hf5c := stage1_fetch base stage1_decode_0x5c
  have hf60 := stage1_fetch base stage1_decode_0x60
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
  generalize stage1WordsProgram base = prog at *
  have hm1 : (-1 : BitVec 64) = 0xffffffffffffffff#64 := by decide
  rw [hm1]
  simp only [ringMem, ringZero, frameSlots, s1xStack, extraMem, CalleeSaved.ofState, State.readVReg64]
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-! ## `.Ldrain_ring_sync` (`0x1034` → `0x1068` `.Ldrain_ring`) -/

private theorem ccmp_chain_eq_materialize (v13 v30 : BitVec 128) :
    let w9 := lane32 v13 3
    let w10 := w9 >>> 24
    let w11 := (w9 >>> 16) &&& 0xff#32
    let w12 := (w9 >>> 8) &&& 0xff#32
    let c1 : Bool := !BitVec.ult w10 12#32
    let c2 : Bool := if !c1 then !BitVec.ult w11 14#32 else true
    let c3 : Bool := if !c2 then !BitVec.ult w12 15#32 else true
    (if c3 then ((lane8 v30 15).zeroExtend 64 ||| 0x8000#64) else 0#64) =
      materializeIncomplete v13 v30 := by
  dsimp only
  unfold materializeIncomplete
  have h3 : ((3 : Fin 4) : Nat) = 3 := rfl
  have h15 : (lane32 v13 3 >>> 24) = (laneN v13 15).zeroExtend 32 := by
    simp only [lane32, laneN, h3, Nat.reduceMul]; bv_decide
  have h14 : ((lane32 v13 3 >>> 16) &&& 0xff#32) = (laneN v13 14).zeroExtend 32 := by
    simp only [lane32, laneN, h3, Nat.reduceMul]; bv_decide
  have h13 : ((lane32 v13 3 >>> 8) &&& 0xff#32) = (laneN v13 13).zeroExtend 32 := by
    simp only [lane32, laneN, h3, Nat.reduceMul]; bv_decide
  have ha : lane8 v30 15 = laneN v30 15 := rfl
  rw [h15, h14, h13, ha]
  generalize laneN v13 15 = b15
  generalize laneN v13 14 = b14
  generalize laneN v13 13 = b13
  generalize laneN v30 15 = a15
  by_cases hcond : b15 ≥ 12#8 ∨ b14 ≥ 14#8 ∨ b13 ≥ 15#8
  · simp only [hcond, ↓reduceIte]
    have ht : (if !(if !(!BitVec.ult (BitVec.zeroExtend 32 b15) 12#32) then
        !BitVec.ult (BitVec.zeroExtend 32 b14) 14#32 else true) then
        !BitVec.ult (BitVec.zeroExtend 32 b13) 15#32 else true) = true := by
      rcases hcond with h | h | h <;> (revert h; bv_decide)
    rw [ht]; simp only [↓reduceIte]; bv_decide
  · simp only [hcond, ↓reduceIte]
    have h1 : ¬ (b15 ≥ 12#8) := fun h => hcond (Or.inl h)
    have h2 : ¬ (b14 ≥ 14#8) := fun h => hcond (Or.inr (Or.inl h))
    have h3' : ¬ (b13 ≥ 15#8) := fun h => hcond (Or.inr (Or.inr h))
    have hf : (if !(if !(!BitVec.ult (BitVec.zeroExtend 32 b15) 12#32) then
        !BitVec.ult (BitVec.zeroExtend 32 b14) 14#32 else true) then
        !BitVec.ult (BitVec.zeroExtend 32 b13) 15#32 else true) = false := by
      revert h1 h2 h3'; bv_decide
    rw [hf]; rfl

/-! ### NEON single-step helpers (local copies of the `n_*` lemmas used by `Utf8Asm.lean`) -/

private theorem tc_state_setPC_self {s : State} {p : BitVec 64} (h : s.pc = p) : s = s.setPC p := by
  subst h; cases s; rfl

private theorem tc_umovB15
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11111#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      ((s.writeReg64 (.gpr rd) ((lane8 a 15).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovB15 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

private theorem tc_umovS3
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11100#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      ((s.writeReg64 (.gpr rd) ((lane32 a 3).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovS3 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

private theorem tc_dup4s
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

syntax "tcstepR " term:max term:max term:max : tactic
macro_rules
  | `(tactic| tcstepR $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by decide) ?_)

/-- GPRs preserved by `.Ldrain_ring_sync`. -/
def drainSyncGprs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x14, .x15, .x16, .x17, .x18, .x19, .x20,
   .x21, .x22, .x23, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers preserved by `.Ldrain_ring_sync`: all except `v14`, `v15`. -/
def drainSyncVregs : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5,
   16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

private theorem tc_condCC_true : ConditionHolds CondCode.CC { c := true } = false := rfl
private theorem tc_condCS_true : ConditionHolds CondCode.CS { c := true } = true := rfl
private theorem tc_lane32_3 (v : BitVec 128) : lane32 v 3 = (v >>> 96).truncate 32 := rfl
private theorem tc_lane8_15 (v : BitVec 128) : lane8 v 15 = (v >>> 120).truncate 8 := rfl
private theorem tc_laneN_13 (v : BitVec 128) : laneN v 13 = (v >>> 104).truncate 8 := rfl
private theorem tc_laneN_14 (v : BitVec 128) : laneN v 14 = (v >>> 112).truncate 8 := rfl
private theorem tc_laneN_15 (v : BitVec 128) : laneN v 15 = (v >>> 120).truncate 8 := rfl

set_option maxRecDepth 100000 in
/-- `.Ldrain_ring_sync`, first half (`0x1034` → `0x105c`): `x24 = materializeIncomplete v13 v30`. -/
private theorem drain_ring_sync_mat (base : BitVec 64) (s : State) (F : SepProp)
    (hpc : s.pc = base + 0x1140#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x1168#64) s F
      (sepPost (fun sf =>
          sf.readReg64 .x24 = materializeIncomplete (s.readVReg128 13#5) (s.readVReg128 30#5) ∧
          sf.sp = s.sp ∧ GprsEq drainSyncGprs s sf ∧ ∀ i, sf.readVReg128 i = s.readVReg128 i) F) := by
  have hf1034 := stage1_fetch base stage1_decode_0x1140
  have hf1038 := stage1_fetch base stage1_decode_0x1144
  have hf103c := stage1_fetch base stage1_decode_0x1148
  have hf1040 := stage1_fetch base stage1_decode_0x114c
  have hf1044 := stage1_fetch base stage1_decode_0x1150
  have hf1048 := stage1_fetch base stage1_decode_0x1154
  have hf104c := stage1_fetch base stage1_decode_0x1158
  have hf1050 := stage1_fetch base stage1_decode_0x115c
  have hf1054 := stage1_fetch base stage1_decode_0x1160
  have hf1058 := stage1_fetch base stage1_decode_0x1164
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, drainSyncGprs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (tc_state_setPC_self hpc) ?_
  tcstepR tc_umovB15 (base + 0x1140#64) (base + 0x1144#64)
  tcstepR tc_umovS3 (base + 0x1144#64) (base + 0x1148#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?x24, ?rest⟩, Entails.refl _⟩
  case rest =>
    and_intros <;> first | wp_norm_lhs | (intro i; wp_norm_lhs)
  case x24 =>
    conv => lhs; simp only [wp_norm, arm64_norm]
    generalize s.readVReg128 13#5 = v13
    generalize s.readVReg128 30#5 = v30
    simp only [tc_condCC_true, tc_condCS_true, materializeIncomplete, tc_lane32_3, tc_lane8_15,
      tc_laneN_13, tc_laneN_14, tc_laneN_15]
    bv_decide

set_option maxRecDepth 100000 in
/-- `.Ldrain_ring_sync`, second half (`0x105c` → `0x1068`): `v14 = splat32 w26`,
    `v15 = splat32 (w26 + 32)`. -/
private theorem drain_ring_sync_dup (base : BitVec 64) (s : State) (F : SepProp)
    (hpc : s.pc = base + 0x1168#64) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + 0x1174#64) s F
      (sepPost (fun sf =>
          sf.readVReg128 14#5 = splat32 ((s.readReg64 .x26).truncate 32) ∧
          sf.readVReg128 15#5 = splat32 ((s.readReg64 .x26).truncate 32 + 32#32) ∧
          sf.readReg64 .x24 = s.readReg64 .x24 ∧
          sf.sp = s.sp ∧ GprsEq drainSyncGprs s sf ∧ VregsEq drainSyncVregs s sf) F) := by
  have hf105c := stage1_fetch base stage1_decode_0x1168
  have hf1060 := stage1_fetch base stage1_decode_0x116c
  have hf1064 := stage1_fetch base stage1_decode_0x1170
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, drainSyncGprs, drainSyncVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (tc_state_setPC_self hpc) ?_
  tcstepR tc_dup4s (base + 0x1168#64) (base + 0x116c#64)
  wp_step
  tcstepR tc_dup4s (base + 0x1170#64) (base + 0x1174#64)
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?v14, ?v15, ?rest⟩, Entails.refl _⟩
  case rest =>
    and_intros <;> wp_norm_lhs
  case v14 =>
    wp_norm_lhs
  case v15 =>
    wp_norm_lhs

/-- Low-level register spec for `.Ldrain_ring_sync` (`0x1034` → `0x1068` `.Ldrain_ring`):
    materializes `x24 = materializeIncomplete v13 v30`, sets `v14 = splat32 w26` and
    `v15 = splat32 (w26 + 32)`, and leaves memory (`F`) untouched. -/
theorem drain_ring_sync_regs (base : BitVec 64) (s : State) (F : SepProp)
    (hpc : s.pc = base + Stage1Labels.drain_ring_sync) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring) s F
      (sepPost (fun sf =>
          sf.readReg64 .x24 = materializeIncomplete (s.readVReg128 13#5) (s.readVReg128 30#5) ∧
          sf.readVReg128 14#5 = splat32 ((s.readReg64 .x26).truncate 32) ∧
          sf.readVReg128 15#5 = splat32 ((s.readReg64 .x26).truncate 32 + 32#32) ∧
          sf.sp = s.sp ∧ GprsEq drainSyncGprs s sf ∧ VregsEq drainSyncVregs s sf) F) := by
  change s.pc = base + 0x1140#64 at hpc
  show SepWP _ (base + 0x1174#64) _ _ _
  refine SepWP.seq (drain_ring_sync_mat base s F hpc hrun) ?_
  intro sm Pm hpcm hrunm ⟨⟨m24, msp, mg, mv⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (drain_ring_sync_dup base sm F hpcm hrunm) ?_
  intro sf Pf _ _ ⟨⟨f14, f15, f24, fsp, fg, fv⟩, hentf⟩
  refine ⟨⟨f24.trans m24, ?_, ?_, fsp.trans msp, fun r hr => (fg r hr).trans (mg r hr),
    fun i hi => (fv i hi).trans (mv i)⟩, hentf⟩
  · rw [f14, mg .x26 (by simp [drainSyncGprs])]
  · rw [f15, mg .x26 (by simp [drainSyncGprs])]

/-- **`.Ldrain_ring_sync`** (`0x1140` → `0x1174` `.Ldrain_ring`): converts a Mode 2
    `LoopState .utf8` into `DrainState` at `k = 0`. -/
theorem drain_ring_sync_spec (base : BitVec 64) (s : State) (F : SepProp)
    (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.drain_ring_sync) (hrun : s.status = .Running)
    (hl : LoopState .utf8 input lut out bmap spv x18v thresh n arr bm r s) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring) s F
      (sepPost (fun sf => DrainState input lut out spv x18v n 0 arr r sf) F) := by
  have htrunc : (BitVec.ofInt 64 (64 * (n : Int) - 256)).truncate 32 = baseIdxOf n := by
    apply BitVec.eq_of_toNat_eq
    simp only [baseIdxOf, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine SepWP.mono (drain_ring_sync_regs base s F hpc hrun) ?_
  intro sf Pf _ _ ⟨⟨h24, h14, h15, hsp, hg, hv⟩, hent⟩
  have gk : ∀ reg, reg ∈ drainSyncGprs → sf.readReg64 reg = s.readReg64 reg := hg
  have vk : ∀ i, i ∈ drainSyncVregs → sf.readVReg128 i = s.readVReg128 i := hv
  obtain ⟨_, _, h26, _, _, hdef⟩ := hl.mode
  refine ⟨{
    sp := hsp.trans hl.sp
    x18 := (gk .x18 (by simp [drainSyncGprs])).trans hl.x18
    x28 := (gk .x28 (by simp [drainSyncGprs])).trans hl.consts.x28
    inString := (gk .x22 (by simp [drainSyncGprs])).trans hl.inString
    utf8 := by
      rw [vk 12#5 (by decide), vk 13#5 (by decide), h24]
      exact utf8Inv_of_deferred hdef
    x16 := by rw [gk .x16 (by simp [drainSyncGprs])]; simpa using hl.ring.idx
    slots := hl.ring.slots
    v14 := by simpa [h26, htrunc] using h14
    v15 := by simpa [h26, htrunc] using h15
    x2 := by rw [gk .x2 (by simp [drainSyncGprs])]; simpa using hl.x2
    written := by simpa using hl.written
  }, hent⟩

/-! ## `.Lfinish` / `.Lepilogue` / `.Lret_zero` -/

/-- Return value of `_simdjson_stage1_lut` as computed by `.Lfinish`:
    `-2` on a UTF-8 error (`v12 ≠ 0 ∨ x24 ≠ 0`), else `-1` inside an unclosed string
    (`x22 ≠ 0`), else the number of indices written, `(x2 - out) >>> 2`. -/
def stage1Result (v12 : BitVec 128) (x24 x22 x2 out : BitVec 64) : BitVec 64 :=
  if v12 ≠ 0#128 ∨ x24 ≠ 0#64 then BitVec.ofInt 64 (-2)
  else if x22 ≠ 0#64 then BitVec.ofInt 64 (-1)
  else (x2 - out) >>> 2

theorem stage1Result_utf8_err {v12 : BitVec 128} {x24 : BitVec 64} (x22 x2 out : BitVec 64)
    (h : v12 ≠ 0#128 ∨ x24 ≠ 0#64) :
    stage1Result v12 x24 x22 x2 out = BitVec.ofInt 64 (-2) := by
  simp [stage1Result, h]

theorem stage1Result_unclosed {v12 : BitVec 128} {x24 x22 : BitVec 64} (x2 out : BitVec 64)
    (hv : v12 = 0#128) (h24 : x24 = 0#64) (h22 : x22 ≠ 0#64) :
    stage1Result v12 x24 x22 x2 out = BitVec.ofInt 64 (-1) := by
  simp [stage1Result, hv, h24, h22]

theorem stage1Result_count {v12 : BitVec 128} {x24 x22 : BitVec 64} (x2 out : BitVec 64)
    (hv : v12 = 0#128) (h24 : x24 = 0#64) (h22 : x22 = 0#64) :
    stage1Result v12 x24 x22 x2 out = (x2 - out) >>> 2 := by
  simp [stage1Result, hv, h24, h22]

/-- `fmov x9, d12; umov x10, v12.d[1]; orr x9, x9, x10; orr x9, x9, x24` is zero iff
    `v12 = 0 ∧ x24 = 0`. -/
theorem finish_test_eq_zero_iff (v12 : BitVec 128) (x24 : BitVec 64) :
    (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) = 0#64 ↔
      (v12 = 0#128 ∧ x24 = 0#64) := by
  constructor
  · intro h; constructor <;> bv_bits
  · rintro ⟨rfl, rfl⟩; decide

/-- `.Lfinish` / `.Lret_unclosed` / `.Lret_utf8_err` up to `.Lepilogue` (`0x12cc` → `0x12f0`):
    computes the return value in `x0`; reads `out` from `[sp + 296]`. -/
theorem finish_front (base : BitVec 64) (s : State) (F : SepProp)
    (spv : BitVec 64) (v12 : BitVec 128) (x24 x22 x2 out : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.finish) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hv12 : s.readVReg128 12#5 = v12) (h24 : s.readReg64 .x24 = x24)
    (h22 : s.readReg64 .x22 = x22) (h2 : s.readReg64 .x2 = x2) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.epilogue) s
      (((spv + 296#64) ↦₆₄ out) ∗ F)
      (sepPost (fun sf => sf.readReg64 .x0 = stage1Result v12 x24 x22 x2 out ∧
          sf.sp = s.sp ∧ sf.readReg64 .x18 = s.readReg64 .x18)
        (((spv + 296#64) ↦₆₄ out) ∗ F)) := by
  change s.pc = base + 0x12cc#64 at hpc
  show SepWP _ (base + 0x12f0#64) _ _ _
  have hf12cc := stage1_fetch base stage1_decode_0x12cc
  have hf12d0 := stage1_fetch base stage1_decode_0x12d0
  have hf12d4 := stage1_fetch base stage1_decode_0x12d4
  have hf12d8 := stage1_fetch base stage1_decode_0x12d8
  have hf12dc := stage1_fetch base stage1_decode_0x12dc
  have hf12e0 := stage1_fetch base stage1_decode_0x12e0
  have hf12e4 := stage1_fetch base stage1_decode_0x12e4
  have hf12e8 := stage1_fetch base stage1_decode_0x12e8
  have hf12ec := stage1_fetch base stage1_decode_0x12ec
  have hf1328 := stage1_fetch base stage1_decode_0x1328
  have hf132c := stage1_fetch base stage1_decode_0x132c
  have hf1330 := stage1_fetch base stage1_decode_0x1330
  have hf1334 := stage1_fetch base stage1_decode_0x1334
  generalize stage1WordsProgram base = prog at *
  have em2 : BitVec.ofInt 64 (-2) = 18446744073709551614#64 := by decide
  have em1 : BitVec.ofInt 64 (-1) = 18446744073709551615#64 := by decide
  by_cases hbad : v12 ≠ 0#128 ∨ x24 ≠ 0#64
  · have he : (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) ≠ 0#64 := by
      intro h
      have := (finish_test_eq_zero_iff v12 x24).mp h
      rcases hbad with hb | hb
      · exact hb this.1
      · exact hb this.2
    rw [stage1Result_utf8_err x22 x2 out hbad, em2]
    wp_step
    wp_step
    sym_block
    wp_done
  · have hv : v12 = 0#128 := Classical.byContradiction fun h => hbad (Or.inl h)
    have hx : x24 = 0#64 := Classical.byContradiction fun h => hbad (Or.inr h)
    have he : (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) = 0#64 :=
      (finish_test_eq_zero_iff v12 x24).mpr ⟨hv, hx⟩
    by_cases hstr : x22 ≠ 0#64
    · rw [stage1Result_unclosed x2 out hv hx hstr, em1]
      wp_step
      wp_step
      sym_block
      wp_done
    · have hz : x22 = 0#64 := Classical.byContradiction hstr
      rw [stage1Result_count x2 out hv hx hz]
      wp_step
      wp_step
      sym_block
      wp_done

/-- `.Lepilogue` (`0x12f0` → saved `lr`): reload `x19..x30`, `d8..d15`, pop the 304-byte frame,
    `ret`. -/
theorem epilogue_restore (base : BitVec 64) (st : State) (spv : BitVec 64) (c : CalleeSaved)
    (hpc : st.pc = base + Stage1Labels.epilogue) (hrun : st.status = .Running)
    (hsp : st.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) c.x30 st (frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = st.readReg64 .x0 ∧
          sf.sp = spv + 304#64 ∧
          sf.readReg64 .x18 = st.readReg64 .x18 ∧
          calleeSavedPreserved c sf)
        (frameSlots spv c)) := by
  change st.pc = base + 0x12f0#64 at hpc
  have hf12f0 := stage1_fetch base stage1_decode_0x12f0
  have hf12f4 := stage1_fetch base stage1_decode_0x12f4
  have hf12f8 := stage1_fetch base stage1_decode_0x12f8
  have hf12fc := stage1_fetch base stage1_decode_0x12fc
  have hf1300 := stage1_fetch base stage1_decode_0x1300
  have hf1304 := stage1_fetch base stage1_decode_0x1304
  have hf1308 := stage1_fetch base stage1_decode_0x1308
  have hf130c := stage1_fetch base stage1_decode_0x130c
  have hf1310 := stage1_fetch base stage1_decode_0x1310
  have hf1314 := stage1_fetch base stage1_decode_0x1314
  have hf1318 := stage1_fetch base stage1_decode_0x1318
  have hf131c := stage1_fetch base stage1_decode_0x131c
  generalize stage1WordsProgram base = prog at *
  simp only [frameSlots, calleeSavedPreserved]
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lret_zero`** (`0x1320` → saved `lr`): sets `x0 = 0`, restores callee-saved registers,
    pops the 304-byte frame, and returns. -/
theorem ret_zero_spec (base : BitVec 64) (s : State) (spv : BitVec 64) (c : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.ret_zero) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) c.x30 s (frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = 0#64 ∧
          sf.sp = spv + 304#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          calleeSavedPreserved c sf)
        (frameSlots spv c)) := by
  have hfront : SepWP (stage1WordsProgram base) (base + Stage1Labels.epilogue) s (frameSlots spv c)
      (sepPost (fun sm => sm.readReg64 .x0 = 0#64 ∧ sm.sp = s.sp ∧
          sm.readReg64 .x18 = s.readReg64 .x18) (frameSlots spv c)) := by
    change s.pc = base + 0x1320#64 at hpc
    show SepWP _ (base + 0x12f0#64) _ _ _
    have hf1320 := stage1_fetch base stage1_decode_0x1320
    have hf1324 := stage1_fetch base stage1_decode_0x1324
    generalize stage1WordsProgram base = prog at *
    sym_block
    wp_done
  refine SepWP.seq hfront ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, msp, m18⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (epilogue_restore base sm spv c hpcm hrunm (msp.trans hsp) halign) ?_
  intro sf Pf _ _ ⟨⟨f0, fsp, f18, frest⟩, hentf⟩
  exact ⟨⟨f0.trans m0, fsp, f18.trans m18, frest⟩, hentf⟩

/-- Low-level `.Lfinish` + `.Lepilogue` (`0x12cc` → saved `lr`). -/
theorem stage1_finish_epilogue_spec (base : BitVec 64) (s : State) (spv : BitVec 64)
    (c : CalleeSaved) (v12 : BitVec 128) (x24 x22 x2 out : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.finish) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hv12 : s.readVReg128 12#5 = v12) (h24 : s.readReg64 .x24 = x24)
    (h22 : s.readReg64 .x22 = x22) (h2 : s.readReg64 .x2 = x2) :
    SepWP (stage1WordsProgram base) c.x30 s (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = stage1Result v12 x24 x22 x2 out ∧
          sf.sp = spv + 304#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          calleeSavedPreserved c sf)
        (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c)) := by
  refine SepWP.seq (finish_front base s (frameSlots spv c) spv v12 x24 x22 x2 out
    hpc hrun hsp halign hv12 h24 h22 h2) ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, msp, m18⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  have hepi := SepWP.frame_sepPost (F := (spv + 296#64) ↦₆₄ out)
    (epilogue_restore base sm spv c hpcm hrunm (msp.trans hsp) halign)
  refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) hepi) ?_
  intro sf Pf _ _ ⟨⟨f0, fsp, f18, frest⟩, hentf⟩
  exact ⟨⟨f0.trans m0, fsp, f18.trans m18, frest⟩,
    Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩

/-! ## High-level `finish_spec` (from `DrainState` to `stage1Ret input`) -/

private theorem blocksList_eq_map (input : ByteArray) (n : Nat) :
    blocksList input n = (List.range (64 * n)).map (paddedGet input) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hblk : List.ofFn (blockBytes input n) =
        ((List.range 64).map (64 * n + ·)).map (paddedGet input) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, List.length_map, List.length_range]
      · intro i h1 h2
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_map, List.getElem_range]
        rfl
    show blocksList input n ++ List.ofFn (blockBytes input n) = _
    rw [ih, hblk, show 64 * (n + 1) = 64 * n + 64 by omega, List.range_add, List.map_append]

private theorem blocksList_numBlocks (input : ByteArray) :
    blocksList input (numBlocks input) =
      input.data.toList ++ List.replicate (64 * numBlocks input - input.size) (0x20 : UInt8) := by
  have hm : input.size ≤ 64 * numBlocks input := by unfold numBlocks; omega
  have hsz : input.data.toList.length = input.size := by rw [Array.length_toList]; rfl
  rw [blocksList_eq_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_append, List.length_replicate, hsz]; omega
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    by_cases hi : i < input.size
    · rw [List.getElem_append_left (by omega)]
      simp [paddedGet, hi, ByteArray.get!]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [paddedGet, hi]

private theorem klRun_blocksList_final (input : ByteArray) :
    klRun (blocksList input (numBlocks input)) = isValidUtf8 input := by
  rw [blocksList_numBlocks, klRun_append_spaces, klRun_iff_isValidUtf8]

private theorem stage1Blocks_final_length_le (input : ByteArray) :
    (stage1Blocks input (numBlocks input)).1.length ≤ input.size := by
  have hm : input.size ≤ 64 * numBlocks input := by unfold numBlocks; omega
  rw [stage1Blocks_eq_scan]
  dsimp only
  rw [filter_emitAt_padded _ _ hm]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

private theorem count_bv_final (out : BitVec 64) (k : Nat) (hk : k < 2 ^ 32) :
    (out + BitVec.ofNat 64 (4 * k) - out) >>> 2 = BitVec.ofNat 64 k := by
  have h1 : out + BitVec.ofNat 64 (4 * k) - out = BitVec.ofNat 64 (4 * k) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- **`.Lfinish` → `ret`** given a completed `DrainState` (`k = 4` after `numBlocks input` blocks):
    returns `x0 = stage1Ret input`, restores `sp = spi` and `calleeSavedPreserved c`, and
    preserves `((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c`. -/
theorem finish_spec (base : BitVec 64) (s : State)
    (input : ByteArray) (lut out spi spv x18v : BitVec 64)
    (arr : Nat → BitVec 32) (r : Fin 4 → BitVec 64) (c : CalleeSaved)
    (hsize : input.size < 2 ^ 32)
    (hspv : spv = spi - 304#64) (halign : spv &&& 0xf#64 = 0#64)
    (hpc : s.pc = base + Stage1Labels.finish) (hrun : s.status = .Running)
    (hd : DrainState input lut out spv x18v (numBlocks input) 4 arr r s) :
    SepWP (stage1WordsProgram base) c.x30 s (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = stage1Ret input ∧
          sf.sp = spi ∧
          sf.readReg64 .x18 = x18v ∧
          calleeSavedPreserved c sf)
        (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c)) := by
  have hres : stage1Result (s.readVReg128 12#5) (s.readReg64 .x24) (s.readReg64 .x22)
      (s.readReg64 .x2) out = stage1Ret input := by
    have hfin := utf8Inv_final hd.utf8
    rw [klRun_blocksList_final] at hfin
    have hblk := stage1IndexGlobal_eq_blocks input
    have hidx : (stage1Blocks input (numBlocks input)).1 = (stage1IndexGlobal input).indices.toList := by
      rw [hblk]
    have hstr : (stage1Blocks input (numBlocks input)).2.inString = (stage1IndexGlobal input).unclosedString := by
      rw [hblk]
    have hlen : (stage1Blocks input (numBlocks input)).1.length = (stage1IndexGlobal input).indices.size := by
      rw [hidx, Array.length_toList]
    have hle := stage1Blocks_final_length_le input
    have h2 : s.readReg64 .x2 = out + BitVec.ofNat 64 (4 * (stage1IndexGlobal input).indices.size) := by
      have := hd.x2
      rw [show numBlocks input + 4 - 4 = numBlocks input by omega, hlen] at this
      exact this
    have h22 : s.readReg64 .x22 = encInStr (stage1IndexGlobal input).unclosedString := by
      rw [← hstr]; exact hd.inString
    rw [hlen] at hle
    unfold stage1Ret
    by_cases hv : isValidUtf8 input = false
    · simp only [hv, ↓reduceIte]
      exact stage1Result_utf8_err _ _ _ (hfin.mpr hv)
    · simp only [hv]
      have hgood : ¬ (s.readVReg128 12#5 ≠ 0#128 ∨ s.readReg64 .x24 ≠ 0#64) :=
        fun h => hv (hfin.mp h)
      have hv12 : s.readVReg128 12#5 = 0#128 := Classical.byContradiction fun h => hgood (Or.inl h)
      have hx24 : s.readReg64 .x24 = 0#64 := Classical.byContradiction fun h => hgood (Or.inr h)
      by_cases hu : (stage1IndexGlobal input).unclosedString = true
      · simp only [hu, ↓reduceIte]
        have hne : s.readReg64 .x22 ≠ 0#64 := by rw [h22, hu]; decide
        exact stage1Result_unclosed _ _ hv12 hx24 hne
      · simp only [hu]
        have hz : s.readReg64 .x22 = 0#64 := by rw [h22, Bool.eq_false_iff.mpr hu]; rfl
        rw [stage1Result_count _ _ hv12 hx24 hz, h2]
        exact count_bv_final out _ (by omega)
  refine SepWP.mono (stage1_finish_epilogue_spec base s spv c
    (s.readVReg128 12#5) (s.readReg64 .x24) (s.readReg64 .x22) (s.readReg64 .x2) out
    hpc hrun hd.sp halign rfl rfl rfl rfl) ?_
  intro sf Pf _ _ ⟨⟨f0, fsp, f18, frest⟩, hent⟩
  refine ⟨⟨f0.trans hres, ?_, f18.trans hd.x18, frest⟩, hent⟩
  rw [fsp, hspv]; bv_omega

end SimdJson.Proofs.TailCopyAsm
