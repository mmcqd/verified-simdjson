import SimdJson.Proofs.NumMant.ChunkL2

/-!
# Number mantissa, long integer path: the 20-slot index vectors and the two-register `tbl`s
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (add16 pack16 pack8)

set_option linter.literalFetch false

/-- The table `{v2, v3}`. -/
def vecPair (A B : BitVec 128) : BitVec 5 → BitVec 128 := fun j => if j = 3#5 then B else A

theorem tbl_key (R R' : BitVec 5 → BitVec 128) (h2 : R 2#5 = R' 2#5) (h3 : R 3#5 = R' 3#5)
    (n : Nat) (hn : n < 16 * (1 + 1)) :
    R (2#5 + BitVec.ofNat 5 (n / 16)) = R' (2#5 + BitVec.ofNat 5 (n / 16)) := by
  rcases (show n / 16 = 0 ∨ n / 16 = 1 by omega) with h | h <;> rw [h]
  · exact h2
  · exact h3

theorem tblN16_congr (R R' : BitVec 5 → BitVec 128) (h2 : R 2#5 = R' 2#5)
    (h3 : R 3#5 = R' 3#5) (v : BitVec 128) : tblN 16 1 R 2#5 v = tblN 16 1 R' 2#5 v := by
  rw [tblN16_eq, tblN16_eq]
  congr 1
  funext i
  split
  · rename_i hn; rw [tbl_key R R' h2 h3 _ hn]
  · rfl

theorem tblN8_congr (R R' : BitVec 5 → BitVec 128) (h2 : R 2#5 = R' 2#5)
    (h3 : R 3#5 = R' 3#5) (v : BitVec 128) : tblN 8 1 R 2#5 v = tblN 8 1 R' 2#5 v := by
  rw [tblN8_eq, tblN8_eq]
  congr 1
  funext i
  split
  · rename_i hn; rw [tbl_key R R' h2 h3 _ hn]
  · rfl

theorem chunkL3 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (V2 V3 : BitVec 128) (il2 : Nat) (hil2 : il2 ≤ 2)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 14#5) 19#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.simdInsDup true false 1#5 1#4 15#5 6#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 19#5 4#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame false false 0#2 6#5 16#5 20#5 5#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) = some (.simdTbl true 4#5 1#2 false 2#5 4#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) = some (.simdTbl false 5#5 1#2 false 2#5 5#5))
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 (16 + il2))
    (hv2 : s.readVReg128 2#5 = V2) (hv3 : s.readVReg128 3#5 = V3)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hnext : ∀ (s' : State) (X : BitVec 64), s'.pc = base + (k + 24#64) → s'.status = .Running →
      s'.sp = s.sp → X.truncate 8 = BitVec.ofNat 8 (il2 + 253) →
      s'.readVReg128 4#5 = tblN 16 1 (vecPair V2 V3) 2#5 (add16 C19 (dup16 X)) →
      s'.readVReg128 5#5 = tblN 8 1 (vecPair V2 V3) 2#5 (add8 C20 (dup16 X)) →
      (∀ r : Reg, r ∉ [Reg.x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  rw [tableVec_v19] at hv19
  rw [tableVec_v20] at hv20
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hX : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 + il2)) - 19#32) = X
  have hX8 : X.truncate 8 = BitVec.ofNat 8 (il2 + 253) := by
    rw [← hX]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.truncate 32 (BitVec.ofNat 64 (16 + il2))).toNat = 16 + il2 := by simp; omega
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat] at h1 ⊢
    rw [h1]
    omega
  refine step_dup_at X (by simp) (by simp [hrun]) hf1 (by simp [Reg.fromZRBits, hX])
    (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add16 C19 (dup16 X)
    (fun svc => SimdJson.Proofs.NeonSteps.exec_add16 svc _ _ _ _) (by simp) (by simp [hrun]) hf2
    (by simp [hv19]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add8 C20 (dup16 X) (fun svc => exec_add8 svc _ _ _ _) (by simp)
    (by simp [hrun]) hf3 (by simp [hv20]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf4 (fun svc => exec_tbl2_16 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf5 (fun svc => exec_tbl2_8 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine hnext _ X (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hX8 ?_ ?_ ?_ ?_
  · simp
    rw [tblN16_congr _ (vecPair V2 V3) (by simp [hv2, vecPair]) (by simp [hv3, vecPair])]
  · simp
    rw [tblN8_congr _ (vecPair V2 V3) (by simp [hv2, vecPair]) (by simp [hv3, vecPair])]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp [show ¬ r = Reg.gpr 15#5 from hr]
  · intro i hi
    have h4 : i ≠ 4#5 := by intro e; subst e; simp at hi
    have h5 : i ≠ 5#5 := by intro e; subst e; simp at hi
    have h6 : i ≠ 6#5 := by intro e; subst e; simp at hi
    simp [h4, h5, h6]

end SimdJson.Stage2.NumMant
