import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the two jump tables

`0xdc` → `0x140`: `[fp + 8 cls] := base + arrHandler cls`, `[fp + 128 + 8 cls] := base +
objHandler cls` for every value class `cls < 9` (`adr` + `stp` / `str`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

/-- The 18 jump-table cells. -/
def st_tab (fp : BitVec 64) (f g : Nat → BitVec 64) : SepProp :=
  (fp ↦₆₄ f 0) ∗ ((fp + 8#64) ↦₆₄ f 1) ∗ ((fp + 16#64) ↦₆₄ f 2) ∗ ((fp + 24#64) ↦₆₄ f 3) ∗
  ((fp + 32#64) ↦₆₄ f 4) ∗ ((fp + 40#64) ↦₆₄ f 5) ∗ ((fp + 48#64) ↦₆₄ f 6) ∗
  ((fp + 56#64) ↦₆₄ f 7) ∗ ((fp + 64#64) ↦₆₄ f 8) ∗
  ((fp + 128#64) ↦₆₄ g 0) ∗ ((fp + 136#64) ↦₆₄ g 1) ∗ ((fp + 144#64) ↦₆₄ g 2) ∗
  ((fp + 152#64) ↦₆₄ g 3) ∗ ((fp + 160#64) ↦₆₄ g 4) ∗ ((fp + 168#64) ↦₆₄ g 5) ∗
  ((fp + 176#64) ↦₆₄ g 6) ∗ ((fp + 184#64) ↦₆₄ g 7) ∗ ((fp + 192#64) ↦₆₄ g 8)

theorem st_jump_spec {post : State → SepProp → Prop} {ret : BitVec 64}
    (base : BitVec 64) (s : State) (fp : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp)
    (hfp : s.sp = fp)
    (hpc : s.pc = base + 0xdc#64) (hrun : s.status = .Running)
    (halign : s.sp &&& 0xf#64 = 0#64)
    (hnext : ∀ s' : State, s'.pc = base + 0x140#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) ret s'
        (st_tab fp (fun cls => base + arrHandler cls) (fun cls => base + objHandler cls) ∗ R)
        post) :
    SepWP (machineCode base) ret s (st_tab fp f g ∗ R) post := by
  subst hfp
  have hf0 := stage2_fetch base st_decode_0xdc
  have hf1 := stage2_fetch base st_decode_0xe0
  have hf2 := stage2_fetch base st_decode_0xe4
  have hf3 := stage2_fetch base st_decode_0xe8
  have hf4 := stage2_fetch base st_decode_0xec
  have hf5 := stage2_fetch base st_decode_0xf0
  have hf6 := stage2_fetch base st_decode_0xf4
  have hf7 := stage2_fetch base st_decode_0xf8
  have hf8 := stage2_fetch base st_decode_0xfc
  have hf9 := stage2_fetch base st_decode_0x100
  have hf10 := stage2_fetch base st_decode_0x104
  have hf11 := stage2_fetch base st_decode_0x108
  have hf12 := stage2_fetch base st_decode_0x10c
  have hf13 := stage2_fetch base st_decode_0x110
  have hf14 := stage2_fetch base st_decode_0x114
  have hf15 := stage2_fetch base st_decode_0x118
  have hf16 := stage2_fetch base st_decode_0x11c
  have hf17 := stage2_fetch base st_decode_0x120
  have hf18 := stage2_fetch base st_decode_0x124
  have hf19 := stage2_fetch base st_decode_0x128
  have hf20 := stage2_fetch base st_decode_0x12c
  have hf21 := stage2_fetch base st_decode_0x130
  have hf22 := stage2_fetch base st_decode_0x134
  have hf23 := stage2_fetch base st_decode_0x138
  have hf24 := stage2_fetch base st_decode_0x13c
  show SepWP (stage2WordsProgram base) _ _ _ _
  simp only [st_tab]
  sym_block
  suffices hs : SepWP (stage2WordsProgram base) ret
      ((((s.writeReg64 (Reg.gpr 9#5) (base + 428#64)).writeReg64 (Reg.gpr 10#5)
        (base + 2768#64)).setPC (base + 320#64)).setMem m)
      (st_tab s.sp (fun cls => base + arrHandler cls) (fun cls => base + objHandler cls) ∗ R)
      post by
    simp (config := {decide := true}) only [st_tab, arrHandler, objHandler, sepConj_assoc,
      ↓reduceIte, or_false, false_or, or_true, true_or] at hs
    exact hs
  refine hnext _ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [hrun]
  · simp
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a9, a10⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a9, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10]
  · intro i; simp

end SimdJson.Stage2
