import SimdJson.Proofs.StringSlow.LongParts

/-!
# `.Lstring_copy_long`: the last-32-bytes read

`ldp q2, q3, [x10, #-32]; umin v2.16b, v2.16b, v3.16b; sub x15, x12, #32` (`0x1d1c`–`0x1d24`),
over an abstract state.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem addr_back32 (b : BitVec 64) (x off : Nat) (h : x = off + 32) :
    b + BitVec.ofNat 64 x + -32#64 = b + BitVec.ofNat 64 off := by
  subst h
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  congr 1
  rw [show (32#64 + -32#64) = 0#64 from by decide, BitVec.add_zero]

theorem long_head {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (off : Nat) (L : BitVec 64)
    (hpc : S.pc = base + 0x1d1c#64) (hrun : S.status = .Running)
    (h10 : S.readReg64 .x10 = c.buf + BitVec.ofNat 64 (off + 32)) (h12 : S.readReg64 .x12 = L)
    (hoff : off + 32 ≤ (inBuf c).length)
    (hnext : ∀ S' : State, S'.pc = base + 0x1d28#64 → KeepsV [.x15] [2#5, 3#5] S S' →
      S'.readReg64 .x15 = L - 32#64 →
      S'.readVReg128 2#5 = umin16 (vec16 (inBuf c) off) (vec16 (inBuf c) (off + 16)) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf9 := stage2_fetch base stage2_decode_0x1d1c
  have hf10 := stage2_fetch base stage2_decode_0x1d20
  refine step_ldpQ_in (wb := none) base c entry D off hpc hrun hf9
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (by simp only [evalAddrMode, h10]; rw [addr_back32 _ _ _ rfl]) hoff ?_
  refine step_umin16 (by simp) (by simp [hrun]) hf10 rfl ?_
  simp only [applyWriteback, ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128]
  simp (config := {decide := true}) only [↓reduceIte]
  generalize hV : umin16 (vec16 (inBuf c) off) (vec16 (inBuf c) (off + 16)) = V
  generalize vec16 (inBuf c) off = V2
  generalize vec16 (inBuf c) (off + 16) = V3
  refine long_sub15 base _ L (by simp) (by simp [hrun]) ?_ ?_
  · simp only [Arm64.State.readReg64_setPC, ProofLib.State.readReg64_writeVReg128]; exact h12
  · refine hnext _ (by simp) ⟨by simp [hrun], by simp, ?_, ?_⟩ (by regs_simp []) ?_
    · intro r hr
      have : r ≠ .x15 := by intro h; subst h; simp at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ this,
        ProofLib.State.readReg64_writeVReg128]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [ProofLib.State.readVReg128_writeVReg128, hi.1, hi.2]
    · simp [ProofLib.State.readVReg128_writeVReg128, hV]

end SimdJson.Stage2
