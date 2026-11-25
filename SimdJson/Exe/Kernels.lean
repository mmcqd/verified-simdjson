import SimdJson.Exe.Interface
import SimdJson.Exe.Kernels.Stage1
import SimdJson.Exe.Kernels.Stage2

/-!
# The kernels, inside the executable

`Stage1InExeStatement` and `PipelineInExeStatement`: `stage1_correct` and `Pipeline.pipeline`
moved from the kernels' own words to `exeProgram` with `ProofLib.subroutine_ok_lift_pureWords_process`
(`Kernels/Lift.lean`), which also gives `ProcessFieldsPreserved`. The side conditions: the
kernels' words contain no `svc` or `msr tpidr_el0` (`Kernels/NoSvc1.lean`, `NoSvc2.lean`, by
kernel computation), and `exeProgram` holds them at `ExeLabels.stage1` / `ExeLabels.stage2`
(`Kernels/HasWords.lean`).
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib SimdJson.Generated Kernels

theorem stage1_in_exe : Stage1InExeStatement := by
  intro c entry outData bitmapData bsStart frame hc he
  exact SepWP.mono (stage1_lifted (c, outData, bitmapData, bsStart, frame) entry ⟨hc, he⟩)
    (fun _ _ _ _ ⟨⟨o, b, f, h1, h2, h3, h4, h5⟩, hp⟩ => ⟨o, b, f, h1, h2, h3, h4, h5, hp⟩)

theorem pipeline_in_exe : PipelineInExeStatement := by
  intro c x entry outData bitmapData tapeData strData stackData
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 c2 he
  exact SepWP.mono
    (stage2_lifted ⟨c, x, outData, bitmapData, tapeData, strData, stackData⟩ entry
      ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, he⟩)
    (fun _ _ _ _ ⟨⟨i, t, s, k, g1, g2, g3, g4, g5, g6⟩, hp⟩ =>
      ⟨i, t, s, k, g1, g2, g3, g4, g5, g6, hp⟩)

end SimdJson.Exe
