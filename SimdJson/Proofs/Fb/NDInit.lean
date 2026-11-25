import SimdJson.Proofs.Fb.Pow5

/-!
# Exact fallback: `N = 0`, `D = 1` (`0x2334`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

/-- `str xt, [sp, #imm]`. -/
theorem fb_step_str64_sp {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' fp imm : BitVec 64} {rt : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .X64 (.gpr rt) (.Offset .sp imm)))
    (hsp : s.sp = fp) (halign : fp &&& 0xf#64 = 0#64) (hrt : s.readReg64 (.gpr rt) = v)
    (hstore : SepStore64 (fp + imm) v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m) P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str64 (ea := fp + imm) (wb := none) hpc hrun hfetch
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.spAligned, hsp, halign])
    (by simp [evalAddrMode, hsp]) hrt hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

theorem fb_bigVal_one (f : Nat → BitVec 64) (h : ∀ i, i < 44 → f i = 0#64) :
    bigVal (u64Set f 0 1#64) = 1 := by
  unfold bigVal
  rw [bigValN_succ_low (u64Set f 0 1#64) 43,
    bigValN_eq_zero (fun i hi => by simp only [u64Set]; rw [if_neg (by omega)]; exact h _ (by omega))]
  simp [u64Set]

/-- `0x2334`: `N = 0`, `D = 1`, `x25 = 0`, then `.Lfb_chunk`. -/
theorem fb_nd_init {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (N D : Nat → BitVec 64) (R : SepProp) (s : State)
    (hpc : s.pc = base + 0x2334#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t N' D', t.pc = base + 0x2350#64 → Keeps fbBuildWs s t →
      t.readReg64 .x25 = 0#64 → bigVal N' = 0 → bigVal D' = 1 →
      SepWP (stage2WordsProgram base) tpc t
        (u64Buf (a + 160#64) 44 N' ∗ (u64Buf (a + 512#64) 44 D' ∗ R)) post) :
    SepWP (stage2WordsProgram base) tpc s
      (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ R)) post := by
  have hf0 := stage2_fetch base fb_decode_0x2334
  have hf1 := stage2_fetch base fb_decode_0x2338
  have hf2 := stage2_fetch base fb_decode_0x233c
  have hf3 := stage2_fetch base fb_decode_0x2340
  have hf4 := stage2_fetch base fb_decode_0x2344
  have hf5 := stage2_fetch base fb_decode_0x2348
  have hf6 := stage2_fetch base fb_decode_0x234c
  have hk0 := Keeps.refl fbBuildWs s hrun
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine step_bl (by simp) (by simp [hrun]) hf1 ?_
  refine big_zero_spec base _ (a + 160#64) N _
    (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun])
    (by regs_simp [hsp]) ?_
  intro t1 N1 hpc1 hk1 _ hN1
  have hpc1' : t1.pc = base + 0x233c#64 := by
    rw [hpc1]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := by rw [hk1.2.1]; simp [hsp]
  rw [sepConj_left_comm]
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine step_bl (by simp) (by simp [hrun1]) hf3 ?_
  refine big_zero_spec base _ (a + 512#64) D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun1])
    (by regs_simp [hsp1]) ?_
  intro t2 D1 hpc2 hk2 hz2 _
  have hpc2' : t2.pc = base + 0x2344#64 := by
    rw [hpc2]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrun2 := hk2.1
  have hsp2 : t2.sp = a := by rw [hk2.2.1]; simp [hsp1]
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine fb_step_str64_sp (v := 1#64) (by simp) (by simp [hrun2]) hf5 (by simp [hsp2]) halign (by regs_simp [])
    (bigBuf_store (i := 0) (by omega) (by simp)) rfl ?_
  intro m
  wp_step
  rw [sepConj_left_comm]
  refine k _ N1 _ (by simp) ?_ (by regs_simp []) hN1 (fb_bigVal_one D1 hz2)
  have e1 : Keeps fbBuildWs s t1 := by
    refine Keeps.trans ?_ (Keeps.mono hk1 (by simp)); keeps_tac hk0
  have e2 : Keeps fbBuildWs s t2 := by
    refine Keeps.trans ?_ (Keeps.mono hk2 (by simp)); keeps_tac e1
  keeps_tac e2

end SimdJson.Stage2
