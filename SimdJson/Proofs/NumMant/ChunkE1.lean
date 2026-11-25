import SimdJson.Proofs.NumMant.ChunkC

/-!
# Number mantissa: short conversion, part 1 (`mov`, `sub`, `dup`, `add`, `tbl`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 tbl16 add16)

set_option linter.literalFetch false

/-- A binary vector instruction at `base + k`, with its operands' values given. -/
theorem step_v2_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {inst : Instr} {rd rn rm : BitVec 5}
    (f : BitVec 128 → BitVec 128 → BitVec 128) (a b : BitVec 128)
    (hexec : ∀ svc, execInstWithSvc svc inst s =
      (s.writeVReg128 rd (f (s.readVReg128 rn) (s.readVReg128 rm))).advancePC)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some inst)
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (f a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn hm
  exact step_vreg_at hpc hrun hfetch hexec hk hnext

/-- A unary vector instruction at `base + k`, with its operand's value given. -/
theorem step_v1_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {inst : Instr} {rd rn : BitVec 5}
    (f : BitVec 128 → BitVec 128) (a : BitVec 128)
    (hexec : ∀ svc, execInstWithSvc svc inst s = (s.writeVReg128 rd (f (s.readVReg128 rn))).advancePC)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some inst)
    (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (f a)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn
  exact step_vreg_at hpc hrun hfetch hexec hk hnext

/-- `dup.16b vd, wn` at `base + k`, with the register's value given. -/
theorem step_dup_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rd rn : BitVec 5} (x : BitVec 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 1#5 1#4 rn rd))
    (hn : s.readReg64 (Reg.fromZRBits rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (dup16 x)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn
  exact step_vreg_at hpc hrun hfetch (fun svc => exec_dup16 svc _ _ _) hk hnext

/-- Part 1 of the short conversion: `mov w13, w15; sub w15, w14, #16; dup.16b v6, w15;
    add.16b v4, v18, v6; tbl.16b v4, {v2}, v4`. -/
theorem chunkE1 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (rd : Nat → UInt8) (D K : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.logicalShift .W32 .ORR (.gpr 13#5) .xzr (.gpr 15#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 14#5) 16#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) = some (.simdInsDup true false 1#5 1#4 15#5 6#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 18#5 4#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) = some (.simdTbl true 4#5 0#2 false 2#5 4#5))
    (hK : K ≤ 15)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 K)
    (hx15 : s.readReg64 .x15 = (rd (D + K)).toBitVec.zeroExtend 64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hv18 : s.readVReg128 18#5 = tableVec 13136)
    (hnext : ∀ (s' : State) (X : BitVec 64), s'.pc = base + (k + 20#64) → s'.status = .Running →
      s'.sp = s.sp → X.truncate 8 = BitVec.ofNat 8 (K + 240) →
      s'.readReg64 .x13 = (rd (D + K)).toBitVec.zeroExtend 64 →
      s'.readVReg128 4#5 = tbl16 (BitVec.ofNat 128 (digitLanes rd D)) (add16 C18 (dup16 X)) →
      (∀ r : Reg, r ∉ [Reg.x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [tableVec_v18] at hv18
  generalize hX : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 K) - 16#32) = X
  have hX8 : X.truncate 8 = BitVec.ofNat 8 (K + 240) := by
    rw [← hX]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.truncate 32 (BitVec.ofNat 64 K)).toNat = K := by simp; omega
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat] at h1 ⊢
    rw [h1]
    omega
  refine step_dup_at X (by simp) (by simp [hrun]) hf2 (by simp [Reg.fromZRBits, hX])
    (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add16 C18 (dup16 X)
    (fun svc => SimdJson.Proofs.NeonSteps.exec_add16 svc _ _ _ _) (by simp) (by simp [hrun]) hf3
    (by simp [hv18]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at tbl16 (BitVec.ofNat 128 (digitLanes rd D)) (add16 C18 (dup16 X))
    (fun svc => SimdJson.Proofs.NeonSteps.exec_tbl16 svc _ _ _ _) (by simp) (by simp [hrun]) hf4
    (by simp [hv2]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine hnext _ X (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hX8 (by simp)
    (by simp) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2]
  · intro i hi
    have h4 : i ≠ 4#5 := by intro e; subst e; simp at hi
    have h6 : i ≠ 6#5 := by intro e; subst e; simp at hi
    simp [h4, h6]

end SimdJson.Stage2.NumMant
