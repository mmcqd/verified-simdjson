import SimdJson.Proofs.StringSlow.LongHead

/-!
# `.Lstring_copy_long`: the last block and the return

`ldp q0, q1, [x13]; stp q0, q1, [x14]; umin v25.16b, v25.16b, v2.16b; strb wzr, [x5], #1; ret`
(`0x1d40`–`0x1d50`), over an abstract state.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem step_ret {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {a : BitVec 64} (hpc : s.pc = a) (hrun : s.status = .Running)
    (hfetch : prog.fetch a = some (.ret (.gpr 30#5)))
    (hnext : SepWP prog target_pc (s.setPC (s.readReg64 .x30)) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := s.setPC (s.readReg64 .x30)) hpc hrun hfetch ?_ rfl hnext
  subst hpc; cases s; rfl

/-- The string buffer after the last block and the NUL. -/
def tailStr (c : Call) (bs : List (BitVec 8)) (off o e : Nat) : List (BitVec 8) :=
  ByteSlice.write8 (write32B bs o (vec16 (inBuf c) off) (vec16 (inBuf c) (off + 16))) e 0#8

theorem long_tail {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (off o e : Nat)
    (hpc : S.pc = base + 0x1d40#64) (hrun : S.status = .Running)
    (h13 : S.readReg64 .x13 = c.buf + BitVec.ofNat 64 off)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 o)
    (h5 : S.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 e)
    (hoff : off + 32 ≤ (inBuf c).length) (ho : o + 32 ≤ D.str.length) (he : e + 1 ≤ D.str.length)
    (hnext : ∀ S' : State, S'.pc = S.readReg64 .x30 → KeepsV [.x5] [0#5, 1#5, 25#5] S S' →
      S'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 e + 1#64 →
      S'.readVReg128 25#5 = umin16 (S.readVReg128 25#5) (S.readVReg128 2#5) →
      SepWP (machineCode base) target_pc S'
        (LiveMemory base c entry { D with str := tailStr c D.str off o e }) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1d40
  have hf1 := stage2_fetch base stage2_decode_0x1d44
  have hf2 := stage2_fetch base stage2_decode_0x1d48
  have hf3 := stage2_fetch base stage2_decode_0x1d4c
  have hf4 := stage2_fetch base stage2_decode_0x1d50
  refine step_ldpQ_in (wb := none) base c entry D off hpc hrun hf0
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (by simp only [evalAddrMode, h13, BitVec.add_zero]) hoff ?_
  refine step_stpQ_str (wb := none) base c entry D o (by simp) (by simp [hrun]) hf1
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (by simp only [evalAddrMode, applyWriteback, Arm64.State.readReg64_setPC,
      ProofLib.State.readReg64_writeVReg128, h14, BitVec.add_zero]) ho ?_
  intro m
  simp only [applyWriteback, ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128]
  simp (config := {decide := true}) only [↓reduceIte]
  refine step_umin16 (by simp) (by simp [hrun]) hf2 rfl ?_
  refine SepWP.step_str8 (wb := some (Reg.gpr 5#5, c.strbuf + BitVec.ofNat 64 e + 1#64))
    (by simp) (by simp [hrun]) hf3 rfl
    (by simp only [evalAddrMode, Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
      ProofLib.State.readReg64_writeVReg128, h5]) rfl
    (store8_str base c entry _ e 0#8 (by rw [write32B_length _ _ _ _ ho]; omega)) rfl ?_
  intro m2
  simp only [applyWriteback]
  refine step_ret (by simp) (by simp [hrun]) hf4 ?_
  refine hnext _ (by simp [ProofLib.State.readReg64_writeVReg128]) ⟨by simp [hrun], by simp, ?_, ?_⟩
    (by simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem]; regs_simp []) ?_
  · intro r hr
    have : r ≠ .x5 := by intro h; subst h; simp at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ this, ProofLib.State.readReg64_writeVReg128]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_setMem, hi.1, hi.2.1,
      hi.2.2]
  · simp [ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_setMem]

end SimdJson.Stage2
