import SimdJson.Proofs.NumFrac.Skip
import SimdJson.Proofs.NumMant.ChunkL3

/-!
# Number mantissa, long fraction path: the 20-slot index vectors with the point skipped and the
two-register `tbl`s
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Proofs.NeonSteps (add16)

set_option linter.literalFetch false

theorem nf_chunkF3 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (V2 V3 : BitVec 128) (e il : Nat) (he : e ≤ 31)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 15#5) 20#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.simdInsDup true false 1#5 1#4 10#5 6#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdInsDup true false 1#5 1#4 14#5 7#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 19#5 4#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.simdThreeSame false false 0#2 6#5 16#5 20#5 5#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.simdThreeSame true false 0#2 7#5 7#5 4#5 0#5))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.simdThreeSame false false 0#2 7#5 7#5 5#5 1#5))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.simdThreeSame true true 0#2 0#5 16#5 4#5 4#5))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.simdThreeSame false true 0#2 1#5 16#5 5#5 5#5))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.simdTbl true 4#5 1#2 false 2#5 4#5))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.simdTbl false 5#5 1#2 false 2#5 5#5))
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 e)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hv2 : s.readVReg128 2#5 = V2) (hv3 : s.readVReg128 3#5 = V3)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hnext : ∀ (s' : State) (X : BitVec 64), s'.pc = base + (k + 44#64) → s'.status = .Running →
      s'.sp = s.sp → X.truncate 8 = BitVec.ofNat 8 (e + 236) →
      s'.readVReg128 4#5 = tblN 16 1 (vecPair V2 V3) 2#5 (sub16 (add16 C19 (dup16 X))
        (cmge16 (add16 C19 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))) →
      s'.readVReg128 5#5 = tblN 8 1 (vecPair V2 V3) 2#5 (sub8 (add8 C20 (dup16 X))
        (cmge8 (add8 C20 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))) →
      (∀ r : Reg, r ∉ [Reg.x10] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  rw [tableVec_v19] at hv19
  rw [tableVec_v20] at hv20
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hX : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 e) - 20#32) = X
  have hX8 : X.truncate 8 = BitVec.ofNat 8 (e + 236) := by
    rw [← hX]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  refine step_dup_at X (by simp) (by simp [hrun]) hf1 (by simp [Reg.fromZRBits, hX])
    (by rw [BitVec.add_assoc]) ?_
  refine step_dup_at (BitVec.ofNat 64 il) (by simp) (by simp [hrun]) hf2
    (by simp [Reg.fromZRBits, hx14]) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add16 C19 (dup16 X)
    (fun svc => SimdJson.Proofs.NeonSteps.exec_add16 svc _ _ _ _) (by simp) (by simp [hrun]) hf3
    (by simp [hv19]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add8 C20 (dup16 X) (fun svc => exec_add8 svc _ _ _ _) (by simp)
    (by simp [hrun]) hf4 (by simp [hv20]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at cmge16 (add16 C19 (dup16 X)) (dup16 (BitVec.ofNat 64 il))
    (fun svc => exec_cmge16 svc _ _ _ _) (by simp) (by simp [hrun]) hf5
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at cmge8 (add8 C20 (dup16 X)) (dup16 (BitVec.ofNat 64 il))
    (fun svc => exec_cmge8 svc _ _ _ _) (by simp) (by simp [hrun]) hf6
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at sub16 (add16 C19 (dup16 X))
    (cmge16 (add16 C19 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))
    (fun svc => exec_sub16 svc _ _ _ _) (by simp) (by simp [hrun]) hf7
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at sub8 (add8 C20 (dup16 X))
    (cmge8 (add8 C20 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))
    (fun svc => exec_sub8 svc _ _ _ _) (by simp) (by simp [hrun]) hf8
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  generalize hI4 : sub16 (add16 C19 (dup16 X))
    (cmge16 (add16 C19 (dup16 X)) (dup16 (BitVec.ofNat 64 il))) = I4
  generalize hI5 : sub8 (add8 C20 (dup16 X))
    (cmge8 (add8 C20 (dup16 X)) (dup16 (BitVec.ofNat 64 il))) = I5
  refine step_vreg_at (by simp) (by simp [hrun]) hf9 (fun svc => exec_tbl2_16 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf10 (fun svc => exec_tbl2_8 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine hnext _ X (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hX8 ?_ ?_ ?_ ?_
  · simp
    rw [tblN16_congr _ (vecPair V2 V3) (by simp [hv2, vecPair]) (by simp [hv3, vecPair]), hI4]
  · simp
    rw [tblN8_congr _ (vecPair V2 V3) (by simp [hv2, vecPair]) (by simp [hv3, vecPair]), hI5]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp [show ¬ r = Reg.gpr 10#5 from hr]
  · intro i hi
    have h0 : i ≠ 0#5 := by intro e; subst e; simp at hi
    have h1 : i ≠ 1#5 := by intro e; subst e; simp at hi
    have h4 : i ≠ 4#5 := by intro e; subst e; simp at hi
    have h5 : i ≠ 5#5 := by intro e; subst e; simp at hi
    have h6 : i ≠ 6#5 := by intro e; subst e; simp at hi
    have h7 : i ≠ 7#5 := by intro e; subst e; simp at hi
    simp [h0, h1, h4, h5, h6, h7]

end SimdJson.Stage2.NumFrac
