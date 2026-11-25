import ProofLib.OpcodeExclusion
import ProofLib.Process.PureMem
import SimdJson.Generated.ExeCode

/-! Stage 1's words contain no `svc` and no `msr tpidr_el0` (kernel computation). -/

namespace SimdJson.Exe.Kernels

open Arm64 Arm64.Process ProofLib SimdJson.Generated

theorem stage1_noSvc :
    (pureWordsProg ExeLabels.stage1 stage1Words).allInstrs (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true := by
  decide +kernel

end SimdJson.Exe.Kernels
