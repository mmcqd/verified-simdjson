import SimdJson.Proofs.TailCopyAsm
import SimdJson.Proofs.SetupLoopAsm

/-!
# Top-Level Composition of `_simdjson_stage1_lut`

Glues the per-block `SepWP` theorems into whole-function statements over
`stage1WordsProgram base`.
-/

namespace SimdJson.Proofs.Stage1Top

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.TailCopyAsm SimdJson.Proofs.SetupLoopAsm

/-! ## Entry: prologue + constant setup (function entry up to the first loop test) -/

/-- Register state on first arrival at the loop head (`.Lmain_loop`) or at `.Ltail_check`:
    nothing consumed yet. -/
structure EntryState (s sf : State) (spi buf len out lut : BitVec 64) : Prop where
  sp  : sf.sp = spi - 224#64
  x0  : sf.readReg64 .x0 = buf
  x1  : sf.readReg64 .x1 = buf + (len &&& ~~~63#64)
  x2  : sf.readReg64 .x2 = out
  x18 : sf.readReg64 .x18 = s.readReg64 .x18
  x19 : sf.readReg64 .x19 = out
  x21 : sf.readReg64 .x21 = 0#64
  x22 : sf.readReg64 .x22 = 0#64
  x23 : sf.readReg64 .x23 = 0#64
  x24 : sf.readReg64 .x24 = 0#64
  x26 : sf.readReg64 .x26 = len &&& 63#64
  consts : LoopConsts lut sf
  v12 : sf.readVReg128 12#5 = 0#128
  v13 : sf.readVReg128 13#5 = 0#128
  v14 : sf.readVReg128 14#5 = splat32 0#32
  v15 : sf.readVReg128 15#5 = splat32 32#32

/-- From the function entry to the first loop test: callee-saved registers are spilled, every
    loop-invariant constant is built, and control is at the loop head if there is at least one
    full block and at `.Ltail_check` otherwise. -/
theorem stage1_entry_spec (base : BitVec 64) (s : State)
    (spi buf len out lut : BitVec 64) (scratch : List (BitVec 8)) (old : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = len)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut) :
    SepWP (stage1WordsProgram base)
      (if buf.ult (buf + (len &&& ~~~63#64)) then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check) s
      (bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) old)
      (sepPost (fun sf => EntryState s sf spi buf len out lut)
        (bytesAt (spi - 224#64) scratch ∗
          frameSlots (spi - 224#64) (CalleeSaved.ofState s))) := by
  have h1 := stage1_prologue_save_spec base s spi buf len out lut scratch old hpc hrun hsp halign
    hx0 hx1 hx2 hx3
  refine SepWP.seq h1 ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨hsp', h0, h1', h2, _, _, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, hv⟩, hent⟩ := hmid
  have hs := stage1_setup_spec base sm Pm lut hpcm hrunm h28 h27 h30 h20 h25 h29
  rw [h0, h1'] at hs
  refine SepWP.mono hs ?_
  intro sf Pf _ _ hfin
  obtain ⟨⟨hc, hv12, hv13, hv14, hv15, hfsp, hg, _⟩, hentf⟩ := hfin
  have gk : ∀ r, r ∈ setupGprs → sf.readReg64 r = sm.readReg64 r := hg
  refine ⟨⟨hfsp.trans hsp', (gk _ (by simp [setupGprs])).trans h0,
    (gk _ (by simp [setupGprs])).trans h1', (gk _ (by simp [setupGprs])).trans h2,
    (gk _ (by simp [setupGprs])).trans h18, (gk _ (by simp [setupGprs])).trans h19,
    (gk _ (by simp [setupGprs])).trans h21, (gk _ (by simp [setupGprs])).trans h22,
    (gk _ (by simp [setupGprs])).trans h23, (gk _ (by simp [setupGprs])).trans h24,
    (gk _ (by simp [setupGprs])).trans h26, hc, hv12, hv13, hv14, hv15⟩, ?_⟩
  exact Entails.trans hentf hent

end SimdJson.Proofs.Stage1Top
