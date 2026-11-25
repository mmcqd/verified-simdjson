import SimdJson.Proofs.StringLoop.Hex
import SimdJson.Proofs.StringLoop.Mem

/-!
# The escape loop: the look-ahead for another `\u`

`ldrh w10, [x12]; mov w2, #0x755c; cmp w10, w2; b.eq .Lu_u_loop; b .Lu_find`, at the four
places it occurs (`0x1bac`, `0x1c70`, `0x1c90`, `0x1cbc`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (isBsU)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

theorem sl_u8_beq (u k : UInt8) : (u == k) = (u.toBitVec == k.toBitVec) := by
  rw [Bool.eq_iff_iff]; simp [UInt8.toBitVec_inj]

theorem sl_bsu_bv (u0 u1 : UInt8) :
    (BitVec.zeroExtend 32 (u1.toBitVec ++ u0.toBitVec) == 30044#32) =
      (u0 == 0x5c && u1 == 0x75) := by
  have h : ∀ a b : BitVec 8, (BitVec.zeroExtend 32 (b ++ a) == 30044#32) =
      (a == 0x5c#8 && b == 0x75#8) := by intro a b; bv_decide
  rw [h, sl_u8_beq u0, sl_u8_beq u1]
  rfl

theorem sl_look_1bac {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (j : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1bac#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j) (hj : j + 2 ≤ c.input.size + 64)
    (hloop : isBsU (numRd c) j = true → ∀ S' : State, S'.pc = base + 0x1b28#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hfind : isBsU (numRd c) j = false → ∀ S' : State, S'.pc = base + 0x1ab8#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1bac
  have hf1 := stage2_fetch base stage2_decode_0x1bb0
  have hf2 := stage2_fetch base stage2_decode_0x1bb4
  have hf3 := stage2_fetch base stage2_decode_0x1bb8
  have hf4 := stage2_fetch base stage2_decode_0x1bbc
  refine SepWP.step_ldrh_bytes (ea := c.buf + BitVec.ofNat 64 j) (ea1 := c.buf + BitVec.ofNat 64 (j + 1))
    (wb := none) hpc hrun hf0 rfl (by simp only [evalAddrMode, h12, BitVec.add_zero])
    (by rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d j hwf (by omega))
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d (j + 1) hwf (by omega)) rfl ?_
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  have hb := sl_bsu_bv (numRd c j) (numRd c (j + 1))
  unfold isBsU at hloop hfind
  generalize numRd c j = u0 at hb hloop hfind
  generalize numRd c (j + 1) = u1 at hb hloop hfind
  clear h12 hf0
  wp_step
  wp_step
  wp_step
  by_cases hc : (u0 == 0x5c && u1 == 0x75) = true
  · rw [if_pos hc]
    exact hloop hc _ rfl (by sl_keeps (sl_k_refl hrun))
  · rw [if_neg hc]
    wp_step
    exact hfind (by simpa using hc) _ rfl (by sl_keeps (sl_k_refl hrun))

theorem sl_look_1c70 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (j : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1c70#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j) (hj : j + 2 ≤ c.input.size + 64)
    (hloop : isBsU (numRd c) j = true → ∀ S' : State, S'.pc = base + 0x1b28#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hfind : isBsU (numRd c) j = false → ∀ S' : State, S'.pc = base + 0x1ab8#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1c70
  have hf1 := stage2_fetch base stage2_decode_0x1c74
  have hf2 := stage2_fetch base stage2_decode_0x1c78
  have hf3 := stage2_fetch base stage2_decode_0x1c7c
  have hf4 := stage2_fetch base stage2_decode_0x1c80
  refine SepWP.step_ldrh_bytes (ea := c.buf + BitVec.ofNat 64 j) (ea1 := c.buf + BitVec.ofNat 64 (j + 1))
    (wb := none) hpc hrun hf0 rfl (by simp only [evalAddrMode, h12, BitVec.add_zero])
    (by rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d j hwf (by omega))
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d (j + 1) hwf (by omega)) rfl ?_
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  have hb := sl_bsu_bv (numRd c j) (numRd c (j + 1))
  unfold isBsU at hloop hfind
  generalize numRd c j = u0 at hb hloop hfind
  generalize numRd c (j + 1) = u1 at hb hloop hfind
  clear h12 hf0
  wp_step
  wp_step
  wp_step
  by_cases hc : (u0 == 0x5c && u1 == 0x75) = true
  · rw [if_pos hc]
    exact hloop hc _ rfl (by sl_keeps (sl_k_refl hrun))
  · rw [if_neg hc]
    wp_step
    exact hfind (by simpa using hc) _ rfl (by sl_keeps (sl_k_refl hrun))

theorem sl_look_1c90 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (j : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1c90#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j) (hj : j + 2 ≤ c.input.size + 64)
    (hloop : isBsU (numRd c) j = true → ∀ S' : State, S'.pc = base + 0x1b28#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hfind : isBsU (numRd c) j = false → ∀ S' : State, S'.pc = base + 0x1ab8#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1c90
  have hf1 := stage2_fetch base stage2_decode_0x1c94
  have hf2 := stage2_fetch base stage2_decode_0x1c98
  have hf3 := stage2_fetch base stage2_decode_0x1c9c
  have hf4 := stage2_fetch base stage2_decode_0x1ca0
  refine SepWP.step_ldrh_bytes (ea := c.buf + BitVec.ofNat 64 j) (ea1 := c.buf + BitVec.ofNat 64 (j + 1))
    (wb := none) hpc hrun hf0 rfl (by simp only [evalAddrMode, h12, BitVec.add_zero])
    (by rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d j hwf (by omega))
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d (j + 1) hwf (by omega)) rfl ?_
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  have hb := sl_bsu_bv (numRd c j) (numRd c (j + 1))
  unfold isBsU at hloop hfind
  generalize numRd c j = u0 at hb hloop hfind
  generalize numRd c (j + 1) = u1 at hb hloop hfind
  clear h12 hf0
  wp_step
  wp_step
  wp_step
  by_cases hc : (u0 == 0x5c && u1 == 0x75) = true
  · rw [if_pos hc]
    exact hloop hc _ rfl (by sl_keeps (sl_k_refl hrun))
  · rw [if_neg hc]
    wp_step
    exact hfind (by simpa using hc) _ rfl (by sl_keeps (sl_k_refl hrun))

theorem sl_look_1cbc {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (j : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1cbc#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j) (hj : j + 2 ≤ c.input.size + 64)
    (hloop : isBsU (numRd c) j = true → ∀ S' : State, S'.pc = base + 0x1b28#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hfind : isBsU (numRd c) j = false → ∀ S' : State, S'.pc = base + 0x1ab8#64 → Keeps [.x2, .x10] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1cbc
  have hf1 := stage2_fetch base stage2_decode_0x1cc0
  have hf2 := stage2_fetch base stage2_decode_0x1cc4
  have hf3 := stage2_fetch base stage2_decode_0x1cc8
  have hf4 := stage2_fetch base stage2_decode_0x1ccc
  refine SepWP.step_ldrh_bytes (ea := c.buf + BitVec.ofNat 64 j) (ea1 := c.buf + BitVec.ofNat 64 (j + 1))
    (wb := none) hpc hrun hf0 rfl (by simp only [evalAddrMode, h12, BitVec.add_zero])
    (by rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d j hwf (by omega))
    (SimdJson.Stage2.NumMant.load_pad8 base c entry d (j + 1) hwf (by omega)) rfl ?_
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  have hb := sl_bsu_bv (numRd c j) (numRd c (j + 1))
  unfold isBsU at hloop hfind
  generalize numRd c j = u0 at hb hloop hfind
  generalize numRd c (j + 1) = u1 at hb hloop hfind
  clear h12 hf0
  wp_step
  wp_step
  wp_step
  by_cases hc : (u0 == 0x5c && u1 == 0x75) = true
  · rw [if_pos hc]
    exact hloop hc _ rfl (by sl_keeps (sl_k_refl hrun))
  · rw [if_neg hc]
    wp_step
    exact hfind (by simpa using hc) _ rfl (by sl_keeps (sl_k_refl hrun))

end SimdJson.Stage2
