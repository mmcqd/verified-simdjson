import SimdJson.Proofs.StringSlow.LongStr

/-!
# `.Lstring_copy_long`: the prefix

`sub x13, x5, x28; orr x13, x13, x19; str x13, [x4], #8; str w12, [x5], #4` and the pointer
setup (`long_setup`): from a concrete state to an abstract one at `0x1d1c`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*])

theorem copy_long_prefix (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (T0 S0 p len : Nat)
    (hpc : s.pc = base + 0x1cf8#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = c.buf) (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * T0))
    (hx5 : s.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 S0) (hx28 : s.readReg64 .x28 = c.strbuf)
    (hx19 : s.readReg64 .x19 = 0x2200000000000000#64) (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx12 : s.readReg64 .x12 = BitVec.ofNat 64 len)
    (hT : T0 < c.tapeCap) (hS : S0 + 4 ≤ d.str.length) (hS56 : S0 < 2 ^ 56)
    (hrest : ∀ S1 : State, S1.pc = base + 0x1d1c#64 → S1.status = .Running → S1.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x5, .x10, .x13, .x14] → S1.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, S1.readVReg128 i = s.readVReg128 i) →
      S1.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * T0) + 8#64 →
      S1.readReg64 .x13 = c.buf + BitVec.ofNat 64 p + 1#64 →
      S1.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 S0 + 4#64 →
      S1.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 S0 + 4#64 + BitVec.ofNat 64 len →
      S1.readReg64 .x10 = c.buf + BitVec.ofNat 64 p + 1#64 + BitVec.ofNat 64 len →
      Run base c entry r S1 (LiveMemory base c entry
        { d with tape := u64Set d.tape T0 (Tape.word Tape.tagString S0).toBitVec,
                 str := ByteSlice.write32 d.str S0 ((BitVec.ofNat 64 len).truncate 32) })) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hx4' : s.readReg64 (Reg.gpr 4#5) = c.tape + BitVec.ofNat 64 (8 * T0) := hx4
  have hx5' : s.readReg64 (Reg.gpr 5#5) = c.strbuf + BitVec.ofNat 64 S0 := hx5
  have hx28' : s.readReg64 (Reg.gpr 28#5) = c.strbuf := hx28
  have hx19' : s.readReg64 (Reg.gpr 19#5) = 0x2200000000000000#64 := hx19
  have hx12' : s.readReg64 (Reg.gpr 12#5) = BitVec.ofNat 64 len := hx12
  have hW : c.strbuf + BitVec.ofNat 64 S0 - c.strbuf ||| 2449958197289549824#64 =
      (Tape.word Tape.tagString S0).toBitVec := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; exact string_word_eq S0 hS56
  unfold Run
  have hf0 := stage2_fetch base stage2_decode_0x1cf8
  have hf1 := stage2_fetch base stage2_decode_0x1cfc
  have hf2 := stage2_fetch base stage2_decode_0x1d00
  have hf3 := stage2_fetch base stage2_decode_0x1d04
  wp_step
  wp_step
  refine SepWP.step_str64 (by simp) (by simp [hrun]) hf2 rfl
    (by simp [evalAddrMode, hx4']; rfl) (by regs_simp [])
    (store64_tape base c entry d T0 (Tape.word Tape.tagString S0).toBitVec hT) rfl ?_
  intro m1
  refine SepWP.step_str32 (wb := some (Reg.gpr 5#5, c.strbuf + BitVec.ofNat 64 S0 + 4#64))
    (by simp) (by simp [hrun]) hf3 rfl
    (by simp only [evalAddrMode, applyWriteback]; rregs [hx5']) rfl
    (store32_str base c entry _ S0 _ (by simp; omega)) rfl ?_
  intro m2
  simp only [applyWriteback, Arm64.State.readReg32]
  rregs [hx12']
  clear hf0 hf1 hf2 hf3
  refine long_setup base _ c.buf (BitVec.ofNat 64 p) (BitVec.ofNat 64 len)
    (c.strbuf + BitVec.ofNat 64 S0 + 4#64) (by simp) (by simp [hrun])
    (by rregs [hx0]) (by rregs [hx9]) (by rregs [hx12']) (by rregs []) ?_
  intro S1 hpc1 hk1 h13 h14 h5 h10
  refine hrest S1 hpc1 hk1.1 (by rw [hk1.2.1]; simp) ?_ (fun i => by rw [hk1.2.2.2 i (by simp)]; simp)
    (by rw [hk1.2.2.1 _ (by simp)]; rregs []) h13 h14 h5 h10
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a4, a5, a10, a13, a14⟩ := hr
  rw [hk1.2.2.1 r (by simp [a5, a10, a13, a14])]
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a5,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13]

end SimdJson.Stage2
