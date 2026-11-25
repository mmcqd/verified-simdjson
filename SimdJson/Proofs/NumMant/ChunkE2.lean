import SimdJson.Proofs.NumMant.ChunkE1

/-!
# Number mantissa: the reduction (`mul`, `uaddlp`, `mul`, `uaddlp`, `mul`, `addp`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Generated

/-- The six reduction instructions on `v4`: `v4 := kRed v4`. -/
theorem chunkE2 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (T : BitVec 128)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.simdThreeSame true false 0#2 21#5 19#5 4#5 4#5))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.simdTwoRegMisc true true 0#2 2#5 4#5 4#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdThreeSame true false 1#2 22#5 19#5 4#5 4#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) = some (.simdTwoRegMisc true true 1#2 2#5 4#5 4#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.simdThreeSame true false 2#2 23#5 19#5 4#5 4#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.simdThreeSame true false 2#2 4#5 23#5 4#5 4#5))
    (hv4 : s.readVReg128 4#5 = T)
    (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hnext : ∀ s' : State, s'.pc = base + (k + 24#64) → s'.status = .Running → s'.sp = s.sp →
      s'.readVReg128 4#5 = kRed T →
      (∀ r : Reg, s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, i ≠ 4#5 → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  rw [tableVec_v21] at hv21
  rw [tableVec_v22] at hv22
  rw [tableVec_v23] at hv23
  refine step_v2_at (mulV 8) T C21 (fun svc => exec_mul16 svc _ _ _ _) hpc hrun
    hf0 hv4 hv21 rfl ?_
  refine step_v1_at (uaddlp 8) (mulV 8 T C21) (fun svc => exec_uaddlp8 svc _ _ _) (by simp)
    (by simp [hrun]) hf1 (by simp) (by rw [BitVec.add_assoc]) ?_
  generalize hU1 : uaddlp 8 (mulV 8 T C21) = U1
  refine step_v2_at (mulV 16) U1 C22 (fun svc => exec_mul8h svc _ _ _ _)
    (by simp) (by simp [hrun]) hf2 (by simp) (by simp [hv22]) (by rw [BitVec.add_assoc]) ?_
  refine step_v1_at (uaddlp 16) (mulV 16 U1 C22)
    (fun svc => exec_uaddlp16 svc _ _ _) (by simp) (by simp [hrun]) hf3 (by simp)
    (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at (mulV 32) (uaddlp 16 (mulV 16 U1 C22)) C23
    (fun svc => exec_mul4s svc _ _ _ _) (by simp) (by simp [hrun]) hf4 (by simp) (by simp [hv23])
    (by rw [BitVec.add_assoc]) ?_
  generalize hM3 : mulV 32 (uaddlp 16 (mulV 16 U1 C22)) C23 = M3
  refine step_v2_at addp4 M3 M3 (fun svc => exec_addp4 svc _ _ _ _) (by simp) (by simp [hrun])
    hf5 (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) ?_ (by intro r; simp) ?_
  · simp
    rw [← hM3, ← hU1]
    rfl
  · intro i hi
    simp [hi]

end SimdJson.Stage2.NumMant
