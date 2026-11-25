import SimdJson.Proofs.Stage2Correct
import SimdJson.Exe.Kernels.Lift
import SimdJson.Exe.Kernels.HasWords
import SimdJson.Exe.Kernels.NoSvc2

/-! `Pipeline.pipeline`, for the copy of Stage 2 inside `exeProgram`. -/

namespace SimdJson.Exe.Kernels

open Arm64 Arm64.Process ProofLib SimdJson.Generated SimdJson.Spec SimdJson.Format

/-- Stage 2's `RegistersRestored` gives the calling convention's. -/
theorem stage2_ccp {entry final : State} (h : Stage2.RegistersRestored entry final) :
    final.sp = entry.sp ∧ CalleeSavedPreserved entry final := by
  obtain ⟨hsp, _, hg, hv⟩ := h
  have e : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat ≤ 15 →
      (final.vregs.read k).truncate 64 = (entry.vregs.read k).truncate 64 := by
    intro k h1 h2
    change (final.readVReg128 k).truncate 64 = (entry.readVReg128 k).truncate 64
    rw [hv k h1 h2]
  refine ⟨hsp, hg _ (by simp), hg _ (by simp), hg _ (by simp), hg _ (by simp), hg _ (by simp),
    hg _ (by simp), hg _ (by simp), hg _ (by simp), hg _ (by simp), hg _ (by simp),
    hg _ (by simp), ?_⟩
  simp only [calleeSavedVRegs, VRegFile.calleeSaved]
  rw [e 8#5 (by decide) (by decide), e 9#5 (by decide) (by decide),
    e 10#5 (by decide) (by decide), e 11#5 (by decide) (by decide),
    e 12#5 (by decide) (by decide), e 13#5 (by decide) (by decide),
    e 14#5 (by decide) (by decide), e 15#5 (by decide) (by decide)]

/-- The ghost data of a Stage 2 call. -/
structure S2Ghost where
  c : Stage1.Call
  x : Pipeline.Extra
  outData : Nat → BitVec 32
  bitmapData : Nat → BitVec 64
  tapeData : Nat → BitVec 64
  strData : List (BitVec 8)
  stackData : List (BitVec 8)

abbrev S2Ghost.c2 (g : S2Ghost) : Stage2.Call :=
  Pipeline.stage2Call g.c g.x (g.bitmapData (Stage1.blockCount g.c.input))

/-- The hypotheses of `PipelineStatement` that do not mention the state. -/
def s2Hyps (g : S2Ghost) : Prop :=
  g.c.WellFormed ∧
  isValidUtf8 g.c.input = true ∧ (stage1IndexGlobal g.c.input).unclosedString = false ∧
  Stage1.HoldsIndices g.outData (Stage1.referenceIndices g.c.input) ∧
  Stage1.HoldsBackslashBitmap g.bitmapData g.c.input ∧
  g.x.padding.length = 64 ∧
  g.c.buf.toNat + g.c.input.size + 128 < 2 ^ 64 ∧
  g.c.out.toNat + 4 * (Pipeline.indexCount g.c + 8) < 2 ^ 64 ∧
  2 * Pipeline.indexCount g.c + 2 ≤ g.x.tapeCap ∧
  Stage1.blockCount g.c.input + 1 ≤ g.c.bitmapCap ∧
  g.strData.length = 3 * g.c.input.size + 64 ∧ g.stackData.length = Stage2.stackBytes

def s2Pre (g : S2Ghost) (s : State) : Prop :=
  s2Hyps g ∧ Stage2.AtEntry ExeLabels.stage2 g.c2 s

def s2Mem (g : S2Ghost) (s : State) : SepProp :=
  Pipeline.CallerMemory g.c g.x s.sp g.outData g.bitmapData g.tapeData g.strData g.stackData

def s2Post (g : S2Ghost) (entry final : State) (memory : SepProp) : Prop :=
  ∃ (idxData' : Nat → BitVec 32) (tapeData' : Nat → BitVec 64)
    (strData' stackData' : List (BitVec 8)),
    (memory ⊢ Stage2.ReadOnlyMemory g.c2 ∗
      Stage2.WritableMemory g.c2 entry.sp idxData' tapeData' strData' stackData' ∗
      Pipeline.Leftover g.c g.outData g.bitmapData) ∧
    strData'.length = 3 * g.c.input.size + 64 ∧ stackData'.length = Stage2.stackBytes ∧
    Stage2Correct g.c.input (Stage2.returnValue final) (Stage2.tapeImage tapeData' strData') ∧
    Stage2.HoldsIndices idxData' (Stage1.referenceIndices g.c.input) ∧
    Stage2.RegistersRestored entry final

theorem stage2_kernel (g : S2Ghost) (s : State) (hp : s2Pre g s) :
    SepWP (pureWordsProg ExeLabels.stage2 stage2Words) (s.readReg64 .x30) s (s2Mem g s)
      (s2Post g s) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, he⟩ := hp
  exact Pipeline.pipeline ExeLabels.stage2 g.c g.x s g.outData g.bitmapData g.tapeData
    g.strData g.stackData h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he

theorem stage2_lifted : ∀ g s, s2Pre g s →
    SepWP exeProgram (s.readReg64 .x30) s (s2Mem g s)
      (fun sf Pf => s2Post g s sf Pf ∧ ProcessFieldsPreserved s sf) :=
  sepWP_lift (addr := ExeLabels.stage2) (words := stage2Words) stage2_kernel
    (fun _ _ _ _ _ hq => by
      obtain ⟨_, _, _, _, _, _, _, _, _, hr⟩ := hq
      exact stage2_ccp hr)
    (fun _ _ hp => ⟨hp.2.pc, hp.2.running, hp.2.sp_aligned⟩)
    stage2_noSvc exe_hasWords_stage2 exe_noExtern (by decide)
    (fun _ _ _ => propext
      ⟨fun h => ⟨h.1, Stage2.AtEntry.mk h.2.1 h.2.2 h.2.3 h.2.4 h.2.5 h.2.6 h.2.7 h.2.8 h.2.9
          h.2.10 h.2.11⟩,
       fun h => ⟨h.1, Stage2.AtEntry.mk h.2.1 h.2.2 h.2.3 h.2.4 h.2.5 h.2.6 h.2.7 h.2.8 h.2.9
          h.2.10 h.2.11⟩⟩)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => funext fun _ => propext
      ⟨fun ⟨i, t, s, k, h1, h2, h3, h4, h5, ⟨r1, r2, r3, r4⟩⟩ =>
          ⟨i, t, s, k, h1, h2, h3, h4, h5, ⟨r1, r2, r3, r4⟩⟩,
       fun ⟨i, t, s, k, h1, h2, h3, h4, h5, ⟨r1, r2, r3, r4⟩⟩ =>
          ⟨i, t, s, k, h1, h2, h3, h4, h5, ⟨r1, r2, r3, r4⟩⟩⟩)

end SimdJson.Exe.Kernels
