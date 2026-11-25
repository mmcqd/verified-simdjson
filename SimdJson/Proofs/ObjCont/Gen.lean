import SimdJson.Proofs.ObjCont.Quote

/-!
# Stage 2 objects: `OBJ_CONT` at any site

`oc_cont_gen`: `NEXT; cmp w10, #0x2c; b.ne .Lobj_not_comma; add x29, x29, #1; NEXT;
cmp w10, #0x22; b.ne .Lfail; OBJ_KEY …` at `base + a`, from the frame of `Inv` at `.objCont`,
given the `OBJ_KEY` part as `oc_KeyAt base c entry a`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`OBJ_CONT` at `base + a`** (site-generic; `.Lobj_not_comma` is the shared `0x1864`). -/
theorem oc_cont_gen (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (a o1 o2 : BitVec 64) (hwf : c.WellFormed)
    (hpc : s.pc = base + a)
    (hf0 : (machineCode base).fetch (base + a) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (a + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf2 : (machineCode base).fetch (base + (a + 8#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 44#12 false))
    (hf3 : (machineCode base).fetch (base + (a + 12#64)) = some (.bCond .NE o1))
    (hf4 : (machineCode base).fetch (base + (a + 16#64)) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hf5 : (machineCode base).fetch (base + (a + 20#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf6 : (machineCode base).fetch (base + (a + 24#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf7 : (machineCode base).fetch (base + (a + 28#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (hf8 : (machineCode base).fetch (base + (a + 32#64)) = some (.bCond .NE o2))
    (ho1 : base + (a + 12#64) + o1 = base + 0x1864#64)
    (ho2 : base + (a + 32#64) + o2 = base + Stage2Labels.fail)
    (hkey : oc_KeyAt base c entry a)
    (hinv0 : InvExceptPC base c entry .objCont σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .objCont σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .objCont σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv0
  generalize hs0 : s.setPC (ctlPC base (inputOf c.input) .objCont) = s0 at hinv0
  have hinv := hinv0
  have hR : ∀ r : Reg, s.readReg64 r = s0.readReg64 r := fun r => by rw [← hs0]; simp
  have hrun : s.status = .Running := by have := hinv.running; rw [← hs0] at this; simpa using this
  have hspS : s.sp = s0.sp := by rw [← hs0]; simp
  have hvS : ∀ i, s.readVReg128 i = s0.readVReg128 i := fun i => by rw [← hs0]; simp
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h
      exact hlt _ h
    · exact hlt 0 hn0
  unfold Run
  refine next_spec base c entry d s a σ.k hpc hrun hf0 hf1 ((hR .x2).trans hinv.x2)
    (by omega) ((hR .x0).trans hinv.x0) hp ?_
  intro s1 hpc1 hkeep1 h2 h9 h10
  have hkeep1' : Keeps [.x2, .x9, .x10] s0 s1 := by
    obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
    exact ⟨hrun1, hsp1.trans hspS, fun r hr => (hr1 r hr).trans (hR r),
      fun i => (hv1 i).trans (hvS i)⟩
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1'
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc1
  have hroot := hok.root_open (by simp)
  rw [idx_getD_eq c hn0] at hroot
  -- not `,`: `.Lobj_not_comma`
  have not_comma : ∀ b : UInt8, s1.readReg64 .x10 = b.toBitVec.zeroExtend 64 → b ≠ 0x2c →
      (b = 0x7d → σ.k < c.indices.size ∧
        Continues base c entry r (.next .objClose { σ with k := σ.k + 1 })) →
      (b ≠ 0x7d → r = none) →
      SepWP (machineCode base) (returnAddress entry) s1 (LiveMemory base c entry d)
        (FinalPost c entry r) := by
    intro b hb10 hb1 hclose hfail
    clear h10 h9
    wp_step
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    have hc1 : (BitVec.zeroExtend 32 b.toBitVec != 44#32) = true := by
      have : b.toBitVec ≠ 44#8 := by
        intro h; apply hb1; exact UInt8.toBitVec_inj.mp h
      simp; bv_decide
    rw [if_pos hc1]
    exact oc_not_comma_spec base c entry σ d s0 _ r b hinv (by simp [ho1])
      ⟨by simp [hrun1], by simp [hsp1], fun r hr => by simp [hr1 r hr], fun i => by simp [hv1]⟩
      (by regs_simp [h2]) (by regs_simp [hb10]) hclose hfail
  by_cases hlt : σ.k < c.indices.size
  · have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_true, Array.getD, dif_pos hlt]
      rfl
    rw [hpk] at h10 h9
    have hstep : step (inputOf c.input) .objCont σ =
        (if byte (inputOf c.input) c.indices[σ.k] == 0x2c then oc_afterComma (inputOf c.input) σ
        else if byte (inputOf c.input) c.indices[σ.k] == 0x7d then
          .next .objClose { σ with k := σ.k + 1 }
        else .fail) := by
      simp only [step, next_some hlt]
      rfl
    rw [hstep] at hres hcont
    by_cases hb1 : byte (inputOf c.input) c.indices[σ.k] = 0x2c
    · -- `,`: a key must follow
      simp only [hb1, beq_self_eq_true, ite_true] at hres hcont
      rw [hb1] at h10
      wp_step
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      wp_step
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      wp_step
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hp1 : (idxFinal c (σ.k + 1)).toNat < c.input.size := by
        rw [idxFinal_toNat c hwf _ hn0]
        have hlt' := (index_facts c.input).2
        split
        · rename_i h; exact hlt' _ h
        · exact hlt' 0 hn0
      refine next_spec base c entry d _ (a + 20#64) (σ.k + 1) (by simp) (by simp [hrun1])
        hf5 (by rw [BitVec.add_assoc]; exact hf6) (by regs_simp [h2]) (by omega)
        (by regs_simp [hr1 .x0 (by simp), hinv.x0]) hp1 ?_
      intro s3 hpc3 hkeep3 h2' h9' h10'
      obtain ⟨hrun3, hsp3, hr3, hv3⟩ := hkeep3
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc3
      have hk3 : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x29] → s3.readReg64 r = s0.readReg64 r := by
        intro r hr
        have hr' : r ∉ [Reg.x2, .x9, .x10] := by
          intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h <;> simp [h]
        have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
        rw [hr3 r hr']
        simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ h29]
        exact hr1 r hr'
      have hx29 : s3.readReg64 .x29 = BitVec.ofNat 64 (σ.count + 1) := by
        rw [hr3 .x29 (by simp)]
        simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState]
        regs_simp [hr1 .x29 (by simp), hinv.x29]
        apply BitVec.eq_of_toNat_eq; simp
      exact oc_quote_spec base c entry σ d s0 s3 r a o2 hwf hkey hinv hlt hf7 hf8 ho2 hpc3 hrun3
        (by rw [hsp3]; simp [hsp1]) (fun i => by rw [hv3]; simp [hv1]) hk3 h2' h9' h10' hx29
        hres hcont
    · refine not_comma _ h10 hb1 ?_ ?_
      · intro hb2
        simp only [hb1, hb2, beq_self_eq_true, ite_true, ite_false, beq_iff_eq] at hcont
        rw [if_neg (by decide)] at hcont
        exact ⟨hlt, hcont⟩
      · intro hb2
        simp only [hb1, hb2, beq_iff_eq, ite_false] at hres
        exact result_fail hres
  · -- the indices are exhausted: the sentinel's byte is `[` or `{`
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    have hstep : step (inputOf c.input) .objCont σ = .fail := by
      simp only [step, next_none hlt]
    rw [hstep] at hres
    rw [hpk] at h10
    refine not_comma _ h10 ?_ ?_ (fun _ => result_fail hres)
    · rcases hroot with h | h <;> rw [h] <;> decide
    · intro h; rcases hroot with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)

end SimdJson.Stage2
