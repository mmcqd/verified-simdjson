import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, long integer path: leading zero and the second 16 bytes
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

/-- `cmp w10, #'0'; b.eq .Lfail; ldr q1, [x12, #16]; sub.16b v3, v1, v16; cmhs.16b v5, v3, v17;
    shrn.8b v5, v5, #4; fmov x13, d5`. -/
theorem chunkL1 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k ofl tfail : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (D : Nat)
    (hwf : c.WellFormed) (hD : D + 32 ≤ c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 48#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bCond .EQ ofl))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.ldrSimd .Q128 1#5 (.Offset (.gpr 12#5) 16#64)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame true true 0#2 16#5 16#5 1#5 3#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.simdThreeSame true true 0#2 17#5 7#5 3#5 5#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.simdImmShift false false 1#4 4#3 16#5 5#5 5#5))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 5#5 13#5))
    (htf : base + (k + 4#64) + ofl = tfail)
    (hx10 : s.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hfail : ∀ s' : State, s'.pc = tfail → s'.status = .Running → s'.sp = s.sp →
      numRd c D = 0x30 → (∀ r : Reg, s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnext : ∀ s' : State, s'.pc = base + (k + 28#64) → s'.status = .Running →
      s'.sp = s.sp → numRd c D ≠ 0x30 →
      s'.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) (D + 16)) →
      s'.readVReg128 3#5 = BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)) →
      (∀ r : Reg, r ∉ [Reg.x13] → s'.readReg64 r = s.readReg64 r) →
      s'.readVReg128 2#5 = s.readVReg128 2#5 →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  by_cases h0 : numRd c D = 0x30
  · rw [if_pos ((zext_eq48 _).mpr h0)]
    exact hfail _ (by simp) (by simp [hrun]) (by simp) h0 (by intro r; simp) (by intro i; simp)
  rw [if_neg (fun e => h0 ((zext_eq48 _).mp e))]
  have hl1 := load_rd64 base c entry d (D + 16) hwf (by omega)
  have hl2 := load_rd64 base c entry d (D + 16 + 8) hwf (by omega)
  rw [show c.buf + BitVec.ofNat 64 (D + 16) = c.buf + BitVec.ofNat 64 D + 16#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]] at hl1
  rw [show c.buf + BitVec.ofNat 64 (D + 16 + 8) = c.buf + BitVec.ofNat 64 D + 16#64 + 8#64 by
    simp [BitVec.ofNat_add, BitVec.add_assoc]] at hl2
  refine step_ldrq_off (by simp [BitVec.add_assoc]) (by simp [hrun]) hf2 (by simp [hx12]) hl1 hl2
    (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf3 (fun svc => exec_sub16 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_cmhs16_at (by simp) (by simp [hrun]) hf4 rfl rfl (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf5 (fun svc => exec_shrn4 svc _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_fmovXD_at (by simp) (by simp [hrun]) hf6 rfl rfl (by rw [BitVec.add_assoc]) ?_
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) h0 ?_ ?_ ?_ ?_ ?_ <;>
    simp [hv16, hv17]
  · have := mask_eq (numRd c) (D + 16)
    simp only [ldVec, Nat.add_assoc, Nat.reduceAdd] at this ⊢
    exact this
  · have := digits_eq (numRd c) (D + 16)
    simp only [ldVec, Nat.add_assoc, Nat.reduceAdd] at this ⊢
    exact this
  · intro r h1 _ _ h2
    exact absurd h2 h1
  · intro i hi
    have h5 : i ≠ 5#5 := by intro e; subst e; simp at hi
    have h3 : i ≠ 3#5 := by intro e; subst e; simp at hi
    have h1 : i ≠ 1#5 := by intro e; subst e; simp at hi
    simp [h5, h3, h1]

end SimdJson.Stage2.NumMant
