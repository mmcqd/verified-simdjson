import SimdJson.Proofs.NumFrac.Pow10
import SimdJson.Proofs.NumFrac.ShortConv
import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, short fraction path: the divisor and the index vector
(`add x15, x7, #1024; ldr d1, [x15, x13, lsl #3]; add w15, w14, w13; sub w10, w15, #16;
add w15, w15, #1; dup v6, w10; dup v7, w14; add v4, v18, v6; cmge v0, v4, v7; sub v4, v4, v0;
tbl v4, {v2}, v4`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Format.Stage2Tables (pow10Double)
open SimdJson.Proofs.NeonSteps (tbl16 add16)

set_option linter.literalFetch false

theorem nf_chunkS2 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (V2 : BitVec 128)
    (il fl : Nat) (ht : il + fl ≤ 15)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 7#5) 1024#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 15#5) (.gpr 13#5) .UXTX 3)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubShift .W32 .ADD (.gpr 15#5) (.gpr 14#5) (.gpr 13#5) .LSL 0))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 15#5) 16#12 false))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.simdInsDup true false 1#5 1#4 10#5 6#5))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.simdInsDup true false 1#5 1#4 14#5 7#5))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 18#5 4#5))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.simdThreeSame true false 0#2 7#5 7#5 4#5 0#5))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.simdThreeSame true true 0#2 0#5 16#5 4#5 4#5))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.simdTbl true 4#5 0#2 false 2#5 4#5))
    (hx7 : s.readReg64 .x7 = c.tables)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 fl)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hv2 : s.readVReg128 2#5 = V2) (hv18 : s.readVReg128 18#5 = tableVec 13136)
    (hnext : ∀ (s' : State) (X : BitVec 64), s'.pc = base + (k + 44#64) →
      s'.status = .Running → s'.sp = s.sp → X.truncate 8 = BitVec.ofNat 8 (il + fl + 240) →
      s'.readReg64 .x15 = BitVec.ofNat 64 (il + fl + 1) →
      s'.readVReg128 1#5 = (BitVec.ofNat 64 (pow10Double fl)).zeroExtend 128 →
      s'.readVReg128 4#5 = tbl16 V2 (sub16 (add16 C18 (dup16 X))
        (cmge16 (add16 C18 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))) →
      (∀ r : Reg, r ∉ [Reg.x10, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  rw [tableVec_v18] at hv18
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine nf_step_ldrd_lsl3 (by simp) (by simp [hrun]) hf1 (by regs_simp [hx7]) (by regs_simp [hx13])
    (nf_load_pow10 base c entry d fl (by omega)) (by rw [BitVec.add_assoc]) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h15 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 il) + (BitVec.truncate 32 (BitVec.ofNat 64 fl) + 1#32)) =
      BitVec.ofNat 64 (il + fl + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  rw [h15]
  generalize hX : BitVec.zeroExtend 64
    (BitVec.truncate 32 (BitVec.ofNat 64 il) + BitVec.truncate 32 (BitVec.ofNat 64 fl) - 16#32) = X
  have hX8 : X.truncate 8 = BitVec.ofNat 8 (il + fl + 240) := by
    rw [← hX]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine step_dup_at X (by simp) (by simp [hrun]) hf5 (by simp [Reg.fromZRBits])
    (by rw [BitVec.add_assoc]) ?_
  refine step_dup_at (BitVec.ofNat 64 il) (by simp) (by simp [hrun]) hf6
    (by simp [Reg.fromZRBits, hx14]) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at add16 C18 (dup16 X)
    (fun svc => SimdJson.Proofs.NeonSteps.exec_add16 svc _ _ _ _) (by simp) (by simp [hrun]) hf7
    (by simp [hv18]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at cmge16 (add16 C18 (dup16 X)) (dup16 (BitVec.ofNat 64 il))
    (fun svc => exec_cmge16 svc _ _ _ _) (by simp) (by simp [hrun]) hf8
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at sub16 (add16 C18 (dup16 X))
    (cmge16 (add16 C18 (dup16 X)) (dup16 (BitVec.ofNat 64 il)))
    (fun svc => exec_sub16 svc _ _ _ _) (by simp) (by simp [hrun]) hf9
    (by simp) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine step_v2_at tbl16 V2 (sub16 (add16 C18 (dup16 X))
      (cmge16 (add16 C18 (dup16 X)) (dup16 (BitVec.ofNat 64 il))))
    (fun svc => SimdJson.Proofs.NeonSteps.exec_tbl16 svc _ _ _ _) (by simp) (by simp [hrun]) hf10
    (by simp [hv2]) (by simp) (by rw [BitVec.add_assoc]) ?_
  refine hnext _ X (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hX8 (by simp)
    (by simp) (by simp) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2]
  · intro i hi
    have h0 : i ≠ 0#5 := by intro e; subst e; simp at hi
    have h1 : i ≠ 1#5 := by intro e; subst e; simp at hi
    have h4 : i ≠ 4#5 := by intro e; subst e; simp at hi
    have h6 : i ≠ 6#5 := by intro e; subst e; simp at hi
    have h7 : i ≠ 7#5 := by intro e; subst e; simp at hi
    simp [h0, h1, h4, h6, h7]

end SimdJson.Stage2.NumFrac
