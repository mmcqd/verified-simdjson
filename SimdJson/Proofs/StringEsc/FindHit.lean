import SimdJson.Proofs.StringSlow.Decodes
import SimdJson.Proofs.StringEsc.Bitmap

/-!
# `.Lu_find_from`, label `4:` (`0x1ae0`)

```
4:  mov  x9, x15
    rbit x15, x15
    clz  x15, x15
    add  x8, x15, x13, lsl #6
    b    .Lu_seg
```
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

theorem find_hit {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (S : State) (w k : BitVec 64)
    (hpc : S.pc = base + 0x1ae0#64) (hrun : S.status = .Running)
    (h15 : S.readReg64 .x15 = w) (h13 : S.readReg64 .x13 = k)
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x8, .x9, .x15] S S' →
      S'.readReg64 .x9 = w →
      S'.readReg64 .x8 = BitVec.ofNat 64 (StringEsc.ctz w) + (k <<< 6) →
      SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1ae0
  have hf1 := stage2_fetch base stage2_decode_0x1ae4
  have hf2 := stage2_fetch base stage2_decode_0x1ae8
  have hf3 := stage2_fetch base stage2_decode_0x1aec
  have hf4 := stage2_fetch base stage2_decode_0x1af0
  have h15' : S.readReg64 (Reg.gpr 15#5) = w := h15
  have h13' : S.readReg64 (Reg.gpr 13#5) = k := h13
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hc : w.reverse.clz = BitVec.ofNat 64 (StringEsc.ctz w) := by
    rw [← ProofLib.reverseBits_eq_reverse, ← ProofLib.ofNat_countLeadingZeros64]
  refine hk _ (by simp) ⟨by simp [hrun], by simp, fun r hr => ?_, fun i => by simp⟩
    (by regs_simp []) (by regs_simp [h13', hc])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a8, a9, a15⟩ := hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a8, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a9,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]

end SimdJson.Stage2
