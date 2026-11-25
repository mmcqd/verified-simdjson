import SimdJson.Proofs.StringFin.Spill

/-!
# `.Lstring_slow`, escape path: `.Lu_done`

`sub x12, x14, x5; sub x12, x12, #4; str w12, [x5]; strb wzr, [x14], #1;
sub x13, x5, x28; orr x13, x13, x19; str x13, [x4], #8; mov x5, x14; ldp x2, x3, [sp, #352]; ret`
(`0x1cd0`–`0x1cf4`), over an abstract state.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*] $(loc)?)

theorem sf_len_eq (B : BitVec 64) (S0 L : Nat) (h : S0 + 4 + L < 2 ^ 64) :
    B + BitVec.ofNat 64 (S0 + 4 + L) - (B + BitVec.ofNat 64 S0) - 4#64 = BitVec.ofNat 64 L := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 S0 = a
  generalize BitVec.ofNat 64 L = l
  bv_omega

theorem sf_align (x : BitVec 64) (h : x &&& 0xf#64 = 0#64) : (x - 432#64) &&& 15#64 = 0#64 := by
  bv_decide

theorem sf_done_steps {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (S0 L T0 : Nat)
    (hpc : S.pc = base + 0x1cd0#64) (hrun : S.status = .Running)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (S0 + 4 + L))
    (h5 : S.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 S0)
    (h28 : S.readReg64 .x28 = c.strbuf) (h19 : S.readReg64 .x19 = 0x2200000000000000#64)
    (h4 : S.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * T0))
    (hsp : S.sp = entry.sp - 432#64) (hal : entry.sp &&& 0xf#64 = 0#64)
    (hT : T0 < c.tapeCap) (hS : S0 + 4 + L + 1 ≤ D.str.length) (hS56 : S0 < 2 ^ 56)
    (hL : S0 + 4 + L < 2 ^ 64)
    (hnext : ∀ S' : State, S'.pc = S.readReg64 .x30 → S'.status = .Running → S'.sp = S.sp →
      (∀ r : Reg, r ∉ [Reg.x2, .x3, .x4, .x5, .x12, .x13, .x14] → S'.readReg64 r = S.readReg64 r) →
      (∀ i : BitVec 5, S'.readVReg128 i = S.readVReg128 i) →
      S'.readReg64 .x2 = D.spill 0 → S'.readReg64 .x3 = D.spill 1 →
      S'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * T0) + 8#64 →
      S'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 (S0 + 4 + L) + 1#64 →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry
        { D with str := ByteSlice.write8 (ByteSlice.write32 D.str S0 ((BitVec.ofNat 64 L).truncate 32))
                   (S0 + 4 + L) 0#8,
                 tape := u64Set D.tape T0 (Tape.word Tape.tagString S0).toBitVec }) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1cd0
  have hf1 := stage2_fetch base stage2_decode_0x1cd4
  have hf2 := stage2_fetch base stage2_decode_0x1cd8
  have hf3 := stage2_fetch base stage2_decode_0x1cdc
  have hf4 := stage2_fetch base stage2_decode_0x1ce0
  have hf5 := stage2_fetch base stage2_decode_0x1ce4
  have hf6 := stage2_fetch base stage2_decode_0x1ce8
  have hf7 := stage2_fetch base stage2_decode_0x1cec
  have hf8 := stage2_fetch base stage2_decode_0x1cf0
  have hf9 := stage2_fetch base stage2_decode_0x1cf4
  have h14' : S.readReg64 (Reg.gpr 14#5) = c.strbuf + BitVec.ofNat 64 (S0 + 4 + L) := h14
  have h5' : S.readReg64 (Reg.gpr 5#5) = c.strbuf + BitVec.ofNat 64 S0 := h5
  have h28' : S.readReg64 (Reg.gpr 28#5) = c.strbuf := h28
  have h19' : S.readReg64 (Reg.gpr 19#5) = 0x2200000000000000#64 := h19
  have h4' : S.readReg64 (Reg.gpr 4#5) = c.tape + BitVec.ofNat 64 (8 * T0) := h4
  wp_step
  wp_step
  rw [sf_len_eq _ _ _ hL]
  refine SepWP.step_str32 (wb := none) (by simp) (by simp [hrun]) hf2 rfl
    (by simp only [evalAddrMode]; rregs [h5']; simp) rfl
    (store32_str base c entry _ S0 _ (by omega)) rfl ?_
  intro m1
  simp only [applyWriteback, Arm64.State.readReg32]
  rregs []
  refine SepWP.step_str8 (wb := some (Reg.gpr 14#5, c.strbuf + BitVec.ofNat 64 (S0 + 4 + L) + 1#64))
    (by simp) (by simp [hrun]) hf3 rfl
    (by simp only [evalAddrMode]; rregs [h14']) rfl
    (store8_str base c entry _ (S0 + 4 + L) 0#8 (by rw [ByteSlice.write32_length _ _ _ (by omega)]; omega)) rfl ?_
  intro m2
  simp only [applyWriteback]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  wp_step
  have hW : c.strbuf + BitVec.ofNat 64 S0 - c.strbuf ||| 2449958197289549824#64 =
      (Tape.word Tape.tagString S0).toBitVec := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]; exact string_word_eq S0 hS56
  rw [hW]
  refine SepWP.step_str64 (wb := some (Reg.gpr 4#5, c.tape + BitVec.ofNat 64 (8 * T0) + 8#64))
    (by simp) (by simp [hrun]) hf6 rfl
    (by simp only [evalAddrMode]; rregs [h4']) (by rregs [])
    (store64_tape base c entry _ T0 (Tape.word Tape.tagString S0).toBitVec hT) rfl ?_
  intro m3
  simp only [applyWriteback]
  clear hW h14' h5' h28' h19' h4' h14 h5 h28 h19 h4 hf0 hf1 hf2 hf3 hf4 hf5 hf6
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize (Tape.word Tape.tagString S0).toBitVec = TW at hnext ⊢
  generalize hDD : LiveMemory base c entry _ = DD at hnext ⊢
  wp_step
  subst hDD
  have hsp' : ((S.sp) &&& 15#64 == 0#64) = true := by
    rw [hsp]; simp only [beq_iff_eq]; exact sf_align _ hal
  refine SepWP.step_ldp64 (wb := none) (by simp) (by simp [hrun]) hf8
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Arm64.State.spAligned, hsp']) (by simp [evalAddrMode, hsp]) rfl
    (sf_load_spill0 base c entry _) (sf_load_spill1 base c entry _) rfl ?_
  simp only [applyWriteback]
  refine step_ret (by simp) (by simp [hrun]) hf9 ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine hnext _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp [ProofLib.State.readVReg128_setMem]) (by rregs []) (by rregs []) (by rregs [BitVec.add_assoc]) (by rregs [BitVec.add_assoc])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a2, a3, a4, a5, a12, a13, a14⟩ := hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a3, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a5, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14]


end SimdJson.Stage2
