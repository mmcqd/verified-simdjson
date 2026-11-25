import SimdJson.Proofs.StrInline.Ok

/-!
# Stage 2 strings, inline copy: the loads and the running minimum

The first nine instructions of the inline copy (`k + 28 … k + 60`): load the 32 bytes after the
opening quote and the mask, and fold them into `v25`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.NeonSteps (lane8)

set_option linter.literalFetch false

theorem inline_vec_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (k : BitVec 64)
    (p len : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + (k + 28#64)) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 0#5) (.gpr 9#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 13#5) 0#64)))
    (hf3 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubExt .W64 .SUB (.gpr 10#5) .sp (.gpr 12#5) .UXTX 0))
    (hf4 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.ldpSimd .Q128 2#5 3#5 (.Offset (.gpr 10#5) 400#64)))
    (hf5 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.simdThreeSame true false 2#2 2#5 3#5 0#5 2#5))
    (hf6 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.simdThreeSame true false 2#2 3#5 3#5 1#5 3#5))
    (hf7 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.simdThreeSame true true 0#2 3#5 13#5 2#5 2#5))
    (hf8 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.simdThreeSame true true 0#2 2#5 13#5 25#5 25#5))
    (hx0 : s.readReg64 .x0 = c.buf) (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx12 : s.readReg64 .x12 = BitVec.ofNat 64 len) (hsp : s.sp = entry.sp - 432#64)
    (hp : p < c.input.size) (hlen : len ≤ 32)
    (hnext : ∀ s' : State, s'.pc = base + (k + 64#64) → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x10, .x13] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 4 ≤ i.toNat → i ≠ 25#5 → s'.readVReg128 i = s.readVReg128 i) →
      (s'.readVReg128 0#5).extractLsb' 0 64 = ByteSlice.readLE (inPad c) (p + 1) 8 →
      (s'.readVReg128 0#5).extractLsb' 64 64 = ByteSlice.readLE (inPad c) (p + 1 + 8) 8 →
      (s'.readVReg128 1#5).extractLsb' 0 64 = ByteSlice.readLE (inPad c) (p + 1 + 16) 8 →
      (s'.readVReg128 1#5).extractLsb' 64 64 = ByteSlice.readLE (inPad c) (p + 1 + 16 + 8) 8 →
      ((∃ i : Fin 16, (lane8 (s'.readVReg128 25#5) i).toNat < 0x20) ↔
        (∃ i : Fin 16, (lane8 (s.readVReg128 25#5) i).toNat < 0x20) ∨
          ∃ j, j < len ∧ ((inPad c).getD (p + 1 + j) 0#8).toNat < 0x20) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have L1 : SepLoad64 (c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64) (LiveMemory base c entry d)
      (ByteSlice.readLE (inPad c) (p + 1) 8) := by
    rw [show c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 = c.buf + BitVec.ofNat 64 (p + 1) by bv_omega]
    exact load_input64_str base c entry d _ hwf (by omega)
  have L2 : SepLoad64 (c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 8#64) (LiveMemory base c entry d)
      (ByteSlice.readLE (inPad c) (p + 1 + 8) 8) := by
    rw [show c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 8#64 = c.buf + BitVec.ofNat 64 (p + 1 + 8)
      by bv_omega]
    exact load_input64_str base c entry d _ hwf (by omega)
  have L3 : SepLoad64 (c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 16#64) (LiveMemory base c entry d)
      (ByteSlice.readLE (inPad c) (p + 1 + 16) 8) := by
    rw [show c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 16#64 = c.buf + BitVec.ofNat 64 (p + 1 + 16)
      by bv_omega]
    exact load_input64_str base c entry d _ hwf (by omega)
  have L4 : SepLoad64 (c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 16#64 + 8#64)
      (LiveMemory base c entry d) (ByteSlice.readLE (inPad c) (p + 1 + 16 + 8) 8) := by
    rw [show c.buf + (BitVec.ofNat 64 p + 1#64) + 0#64 + 16#64 + 8#64 =
      c.buf + BitVec.ofNat 64 (p + 1 + 16 + 8) by bv_omega]
    exact load_input64_str base c entry d _ hwf (by omega)
  have M1 : SepLoad64 (entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64)
      (LiveMemory base c entry d) (ByteSlice.readLE maskBytes (32 - len) 8) := by
    rw [show entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - len) by bv_omega]
    exact load_mask64 base c entry d _ (by omega)
  have M2 : SepLoad64 (entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 8#64)
      (LiveMemory base c entry d) (ByteSlice.readLE maskBytes (32 - len + 8) 8) := by
    rw [show entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 8#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - len + 8) by bv_omega]
    exact load_mask64 base c entry d _ (by omega)
  have M3 : SepLoad64 (entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 16#64)
      (LiveMemory base c entry d) (ByteSlice.readLE maskBytes (32 - len + 16) 8) := by
    rw [show entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 16#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - len + 16) by bv_omega]
    exact load_mask64 base c entry d _ (by omega)
  have M4 : SepLoad64 (entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 16#64 + 8#64)
      (LiveMemory base c entry d) (ByteSlice.readLE maskBytes (32 - len + 16 + 8) 8) := by
    rw [show entry.sp - 432#64 - BitVec.ofNat 64 len + 400#64 + 16#64 + 8#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - len + 16 + 8) by bv_omega]
    exact load_mask64 base c entry d _ (by omega)
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_ldpq (a := c.buf + (BitVec.ofNat 64 p + 1#64)) (by simp) (by simp [hrun]) hf2
    (by regs_simp []) L1 L2 L3 L4 rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_ldpq (a := entry.sp - 432#64 - BitVec.ofNat 64 len) (by simp) (by simp [hrun]) hf4
    (by regs_simp []) M1 M2 M3 M4 rfl ?_
  refine step_orr16_at (by simp) (by simp [hrun]) hf5 (by simp <;> rfl) (by simp <;> rfl) rfl ?_
  refine step_orr16_at (by simp) (by simp [hrun]) hf6 (by simp <;> rfl) (by simp <;> rfl) rfl ?_
  refine step_umin16_at (by simp) (by simp [hrun]) hf7 (by simp <;> rfl) (by simp <;> rfl) rfl ?_
  refine step_umin16_at (by simp) (by simp [hrun]) hf8 (by simp <;> rfl) (by simp <;> rfl) rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine hnext _ (by simp) (by simp [hrun]) (by simp) ?_ ?_ (by simp [extractLsb'_append_lo])
    (by simp [extractLsb'_append_hi]) (by simp [extractLsb'_append_lo])
    (by simp [extractLsb'_append_hi]) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h10, h13⟩ := hr
    simp only [Arm64.State.readReg64_setPC, ProofLib.State.readReg64_writeVReg128,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h13]
  · intro i h4 h25
    have h0 : i ≠ 0#5 := by intro h; subst h; simp at h4
    have h1 : i ≠ 1#5 := by intro h; subst h; simp at h4
    have h2 : i ≠ 2#5 := by intro h; subst h; simp at h4
    have h3 : i ≠ 3#5 := by intro h; subst h; simp at h4
    simp only [ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_setPC,
      ProofLib.State.readVReg128_writeReg64, h0, h1, h2, h3, h25, if_false]
  · simp (config := {decide := true}) only [ProofLib.State.readVReg128_writeVReg128,
      ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64, ↓reduceIte]
    exact v25_after (s.readVReg128 25#5) (inPad c) (p + 1) len hlen

end SimdJson.Stage2
