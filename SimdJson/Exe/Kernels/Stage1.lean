import SimdJson.Exe.Kernels.Lift
import SimdJson.Exe.Kernels.HasWords
import SimdJson.Exe.Kernels.NoSvc1

/-! `stage1_correct`, for the copy of Stage 1 inside `exeProgram`. -/

namespace SimdJson.Exe.Kernels

open Arm64 Arm64.Process ProofLib SimdJson.Generated SimdJson.Spec

theorem truncate_zeroExtend_64 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  bv_decide

/-- Stage 1's `RegistersRestored` gives the calling convention's. -/
theorem stage1_ccp {entry final : State} (h : Stage1.RegistersRestored entry final) :
    final.sp = entry.sp ∧ CalleeSavedPreserved entry final := by
  obtain ⟨hsp, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _,
    d8, d9, d10, d11, d12, d13, d14, d15⟩ := h
  refine ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, ?_⟩
  have e : ∀ (k : BitVec 5) (x : BitVec 64), final.readVReg128 k = x.zeroExtend 128 →
      (final.vregs.read k).truncate 64 = x := by
    intro k x hk
    change (final.readVReg128 k).truncate 64 = x
    rw [hk, truncate_zeroExtend_64]
  simp only [calleeSavedVRegs, VRegFile.calleeSaved]
  rw [e _ _ d8, e _ _ d9, e _ _ d10, e _ _ d11, e _ _ d12, e _ _ d13, e _ _ d14, e _ _ d15]
  rfl

/-- The ghost data of a Stage 1 call. -/
abbrev S1Ghost := Stage1.Call × (Nat → BitVec 32) × (Nat → BitVec 64) × BitVec 64 × Stage1.Frame

def s1Pre (g : S1Ghost) (s : State) : Prop :=
  g.1.WellFormed ∧ Stage1.AtEntry ExeLabels.stage1 g.1 s

def s1Mem (g : S1Ghost) (s : State) : SepProp :=
  Stage1.CallerMemory g.1 g.2.1 g.2.2.1 g.2.2.2.1 ∗ Stage1.StackFrame s.sp g.2.2.2.2

def s1Post (g : S1Ghost) (entry final : State) (memory : SepProp) : Prop :=
  ∃ (outData' : Nat → BitVec 32) (bitmapData' : Nat → BitVec 64) (frame' : Stage1.Frame),
    (memory ⊢ Stage1.CallerMemory g.1 outData' bitmapData' (firstBsBlockOffset g.1.input) ∗
      Stage1.StackFrame entry.sp frame') ∧
    Stage1.returnValue final =
      (if ¬ Stage1.ValidUtf8 g.1.input then -2
       else if Stage1.EndsInsideString g.1.input then -1
       else ((Stage1.referenceIndices g.1.input).size : Int)) ∧
    Stage1.HoldsIndices outData' (Stage1.referenceIndices g.1.input) ∧
    Stage1.HoldsBackslashBitmap bitmapData' g.1.input ∧
    Stage1.RegistersRestored entry final

theorem stage1_lifted : ∀ g s, s1Pre g s →
    SepWP exeProgram (s.readReg64 .x30) s (s1Mem g s)
      (fun sf Pf => s1Post g s sf Pf ∧ ProcessFieldsPreserved s sf) :=
  sepWP_lift (addr := ExeLabels.stage1) (words := stage1Words)
    (fun g s hp => Stage1.stage1_correct ExeLabels.stage1 g.1 s g.2.1 g.2.2.1 g.2.2.2.1
      g.2.2.2.2 hp.1 hp.2)
    (fun _ _ _ _ _ hq => by
      obtain ⟨_, _, _, _, _, _, _, hr⟩ := hq
      exact stage1_ccp hr)
    (fun _ _ hp => ⟨hp.2.pc, hp.2.running, hp.2.sp_aligned⟩)
    stage1_noSvc exe_hasWords_stage1 exe_noExtern (by decide)
    (fun _ _ _ => propext
      ⟨fun ⟨w, ⟨a, b, c, d, e, f, g, h⟩⟩ => ⟨w, ⟨a, b, c, d, e, f, g, h⟩⟩,
       fun ⟨w, ⟨a, b, c, d, e, f, g, h⟩⟩ => ⟨w, ⟨a, b, c, d, e, f, g, h⟩⟩⟩)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => funext fun _ => propext
      ⟨fun ⟨o, b, f, h1, h2, h3, h4, ⟨r1, r2, r3⟩⟩ => ⟨o, b, f, h1, h2, h3, h4, ⟨r1, r2, r3⟩⟩,
       fun ⟨o, b, f, h1, h2, h3, h4, ⟨r1, r2, r3⟩⟩ => ⟨o, b, f, h1, h2, h3, h4, ⟨r1, r2, r3⟩⟩⟩)

end SimdJson.Exe.Kernels
