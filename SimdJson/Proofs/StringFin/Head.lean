import SimdJson.Proofs.StringFin.Facts

/-!
# `.Lstring_slow`, escape path: the entry (`0x19ec`–`0x1a10`)

`stp x2, x3, [sp, #352]; add x12, x0, x9; add x12, x12, #1; add x11, x0, x11; add x14, x5, #4;
add x15, x0, x8; cmp x15, x12; b.lo .Lfail; mov x10, x8; b .Lu_find_from`, over an abstract state.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- The `Data` after the spill `stp`. -/
def sf_spillD (d : Data) (v2 v3 : BitVec 64) : Data :=
  { d with spill := fun i => if i = 1 then v3 else if i = 0 then v2 else d.spill i }

theorem sf_head_steps {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (p q b : Nat)
    (hpc : S.pc = base + 0x19ec#64) (hrun : S.status = .Running)
    (hsp : S.sp = entry.sp - 432#64) (hal : entry.sp &&& 0xf#64 = 0#64)
    (h0 : S.readReg64 .x0 = c.buf) (h9 : S.readReg64 .x9 = BitVec.ofNat 64 p)
    (h11 : S.readReg64 .x11 = BitVec.ofNat 64 q) (h8 : S.readReg64 .x8 = BitVec.ofNat 64 b)
    (hb : c.buf.toNat + b < 2 ^ 64) (hp : c.buf.toNat + (p + 1) < 2 ^ 64)
    (hfail : b < p + 1 → ∀ S' : State, S'.pc = base + Stage2Labels.fail →
      Keeps [.x11, .x12, .x14, .x15] S S' →
      SepWP (machineCode base) target_pc S'
        (LiveMemory base c entry (sf_spillD d (S.readReg64 .x2) (S.readReg64 .x3))) post)
    (hgo : p + 1 ≤ b → ∀ S' : State, S'.pc = base + 0x1abc#64 →
      Keeps [.x10, .x11, .x12, .x14, .x15] S S' →
      S'.readReg64 .x10 = BitVec.ofNat 64 b → S'.readReg64 .x11 = c.buf + BitVec.ofNat 64 q →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (p + 1) →
      S'.readReg64 .x14 = S.readReg64 .x5 + 4#64 →
      SepWP (machineCode base) target_pc S'
        (LiveMemory base c entry (sf_spillD d (S.readReg64 .x2) (S.readReg64 .x3))) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x19ec
  have hf1 := stage2_fetch base stage2_decode_0x19f0
  have hf2 := stage2_fetch base stage2_decode_0x19f4
  have hf3 := stage2_fetch base stage2_decode_0x19f8
  have hf4 := stage2_fetch base stage2_decode_0x19fc
  have hf5 := stage2_fetch base stage2_decode_0x1a00
  have hf6 := stage2_fetch base stage2_decode_0x1a04
  have hf7 := stage2_fetch base stage2_decode_0x1a08
  have hf8 := stage2_fetch base stage2_decode_0x1a0c
  have hf9 := stage2_fetch base stage2_decode_0x1a10
  have hsp' : (S.sp &&& 15#64 == 0#64) = true := by
    rw [hsp]; simp only [beq_iff_eq]; exact sf_align _ hal
  generalize hv2 : S.readReg64 .x2 = v2 at hfail hgo
  generalize hv3 : S.readReg64 .x3 = v3 at hfail hgo
  generalize hv5 : S.readReg64 .x5 = v5 at hgo
  refine SepWP.step_stp64 (wb := none) hpc hrun hf0
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Arm64.State.spAligned, hsp'])
    (by simp [evalAddrMode, hsp]) rfl hv2 hv3
    (sf_store_spill0 base c entry d v2) (sf_store_spill1 base c entry _ v3) rfl ?_
  intro m1
  simp only [applyWriteback]
  have h0' : S.readReg64 (Reg.gpr 0#5) = c.buf := h0
  have h9' : S.readReg64 (Reg.gpr 9#5) = BitVec.ofNat 64 p := h9
  have h11' : S.readReg64 (Reg.gpr 11#5) = BitVec.ofNat 64 q := h11
  have h8' : S.readReg64 (Reg.gpr 8#5) = BitVec.ofNat 64 b := h8
  have h5' : S.readReg64 (Reg.gpr 5#5) = v5 := hv5
  clear hv2 hv3 hf0 h0 h9 h11 h8 hv5 hpc hsp hsp'
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have e1 : c.buf + BitVec.ofNat 64 p + 1#64 = c.buf + BitVec.ofNat 64 (p + 1) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [e1]
  wp_step
  rw [sl_ult_buf _ _ _ hb hp]
  by_cases hlt : b < p + 1
  · rw [decide_eq_true hlt, if_pos (rfl : true = true)]
    refine hfail hlt _ ?_ ?_
    · simp
    · sl_keeps (sl_k_refl hrun)
  · rw [decide_eq_false hlt]
    rw [if_neg (by decide)]
    wp_step
    wp_step
    refine hgo (by omega) _ (by simp) ?_ (by regs_simp [h8']) (by regs_simp [])
      (by regs_simp []) (by regs_simp [])
    sl_keeps (sl_k_refl hrun)

end SimdJson.Stage2
