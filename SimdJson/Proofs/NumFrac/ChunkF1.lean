import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, long fraction path: the second 16 bytes
(`ldr q1, [x12, #16]; sub v3, v1, v16; cmhs v5, v3, v17; shrn v5, v5, #4; fmov x15, d5;
cbz x15, 9f`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

theorem nf_chunkF1 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k o9 t9 : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (D : Nat)
    (hwf : c.WellFormed) (hD : D + 32 ≤ c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldrSimd .Q128 1#5 (.Offset (.gpr 12#5) 16#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.simdThreeSame true true 0#2 16#5 16#5 1#5 3#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdThreeSame true true 0#2 17#5 7#5 3#5 5#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdImmShift false false 1#4 4#3 16#5 5#5 5#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 5#5 15#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) = some (.cbz .W64 false (.gpr 15#5) o9))
    (ht9 : base + (k + 20#64) + o9 = t9)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hgen : ∀ s' : State, s'.pc = t9 → s'.status = .Running → s'.sp = s.sp →
      digitRun (numRd c) (D + 16) 16 = 16 →
      (∀ r : Reg, r ∉ [Reg.x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnext : ∀ s' : State, s'.pc = base + (k + 24#64) → s'.status = .Running →
      s'.sp = s.sp → digitRun (numRd c) (D + 16) 16 < 16 →
      s'.readReg64 .x15 = BitVec.ofNat 64 (nibbleMask (numRd c) (D + 16)) →
      s'.readVReg128 3#5 = BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)) →
      (∀ r : Reg, r ∉ [Reg.x15] → s'.readReg64 r = s.readReg64 r) →
      s'.readVReg128 2#5 = s.readVReg128 2#5 →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hl1 := load_rd64 base c entry d (D + 16) hwf (by omega)
  have hl2 := load_rd64 base c entry d (D + 16 + 8) hwf (by omega)
  rw [show c.buf + BitVec.ofNat 64 (D + 16) = c.buf + BitVec.ofNat 64 D + 16#64 by
    rw [BitVec.ofNat_add, BitVec.add_assoc]] at hl1
  rw [show c.buf + BitVec.ofNat 64 (D + 16 + 8) = c.buf + BitVec.ofNat 64 D + 16#64 + 8#64 by
    simp [BitVec.ofNat_add, BitVec.add_assoc]] at hl2
  refine step_ldrq_off hpc hrun hf0 hx12 hl1 hl2 rfl ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf1 (fun svc => exec_sub16 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_cmhs16_at (by simp) (by simp [hrun]) hf2 rfl rfl (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf3 (fun svc => exec_shrn4 svc _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_fmovXD_at (by simp) (by simp [hrun]) hf4 rfl rfl (by rw [BitVec.add_assoc]) ?_
  have hmask := mask_eq (numRd c) (D + 16)
  simp only [ldVec, Nat.add_assoc, Nat.reduceAdd] at hmask
  have hdl := digits_eq (numRd c) (D + 16)
  simp only [ldVec, Nat.add_assoc, Nat.reduceAdd] at hdl
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have hm' : SimdJson.Proofs.NeonSteps.lane64 (shrn4 (cmhs16
      (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16))) (splat8 10#8))) 0 =
      BitVec.ofNat 64 (nibbleMask (numRd c) (D + 16)) := by rw [← hdl]; exact hmask
  rw [hm']
  have hz := mask_zero_iff (numRd c) (D + 16)
  by_cases h16 : digitRun (numRd c) (D + 16) 16 = 16
  · rw [if_pos (by simp [hz.mpr h16])]
    refine hgen _ (by simp) (by simp [hrun]) (by simp) h16 ?_ ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp [show ¬ r = Reg.gpr 15#5 from hr]
    · intro i hi
      have h5 : i ≠ 5#5 := by intro e; subst e; simp at hi
      have h3 : i ≠ 3#5 := by intro e; subst e; simp at hi
      have h1 : i ≠ 1#5 := by intro e; subst e; simp at hi
      simp [h5, h3, h1]
  rw [if_neg (by simp only [beq_iff_eq]; exact fun e => h16 (hz.mp e))]
  have hlt : digitRun (numRd c) (D + 16) 16 < 16 := by
    have := digitRun_le (numRd c) (D + 16) 16; omega
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hlt (by simp) (by simp) ?_
    (by simp) ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp [show ¬ r = Reg.gpr 15#5 from hr]
  · intro i hi
    have h5 : i ≠ 5#5 := by intro e; subst e; simp at hi
    have h3 : i ≠ 3#5 := by intro e; subst e; simp at hi
    have h1 : i ≠ 1#5 := by intro e; subst e; simp at hi
    simp [h5, h3, h1]

end SimdJson.Stage2.NumFrac
