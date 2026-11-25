import SimdJson.Proofs.Fb.RoundSpec
import SimdJson.Proofs.FbRound.Arith

/-!
# The long division: its calls to the big-integer helpers, over the whole frame

`frMem` is the memory of `FbRoundStatement`; each `fr_call_*` steps one `bl .Lbig_*` at
`base + p` (offset `o`) and continues at `base + p'` (`p' = p + 4`), with the helper's
`Keeps` relative to the state before the `bl`, and `Keeps fbRoundWs` relative to the entry.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

def frMem (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) : SepProp :=
  fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗
    (u64Buf (a + 864#64) 44 T ∗ R)))

theorem frMem_N (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 160#64) 44 N ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D ∗ (u64Buf (a + 864#64) 44 T ∗ R)))) := by
  unfold frMem; rw [sepConj_left_comm]

theorem frMem_D (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 512#64) 44 D ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 864#64) 44 T ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

theorem frMem_T (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 864#64) 44 T ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

theorem frMem_NT (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 864#64) 44 T ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

theorem frMem_TD (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 864#64) 44 T ∗ (u64Buf (a + 512#64) 44 D ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

theorem frMem_TN (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 864#64) 44 T ∗ (u64Buf (a + 160#64) 44 N ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

theorem frMem_ND (a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) :
    frMem a sc N D T R = (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 864#64) 44 T ∗ R)))) := by
  unfold frMem; simp only [sepConj_comm, sepConj_left_comm, sepConj_assoc]

/-- The state right after a `bl`. -/
theorem fr_keeps_bl {ws : List Reg} {s : State} (hrun : s.status = .Running) (h30 : .x30 ∈ ws)
    (v pc : BitVec 64) : Keeps ws s ((s.writeReg64 .x30 v).setPC pc) :=
  Keeps.setPC (Keeps.write (Keeps.refl ws s hrun) h30 (by simp))

/-- Chaining a helper's `Keeps` after a `bl` into the entry's `Keeps fbRoundWs`. -/
theorem fr_keeps_after {ws : List Reg} {s0 s t : State} {v pc : BitVec 64}
    (hk : Keeps fbRoundWs s0 s) (hsub : ∀ r, r ∈ ws → r ∈ fbRoundWs)
    (h : Keeps ws ((s.writeReg64 .x30 v).setPC pc) t) :
    Keeps fbRoundWs s0 t ∧ Keeps (.x30 :: ws) s t := by
  have hrun := hk.1
  refine ⟨Keeps.trans hk (Keeps.trans (fr_keeps_bl hrun (by simp [fbRoundWs]) v pc)
    (Keeps.mono h hsub)), Keeps.trans (fr_keeps_bl hrun (by simp) v pc)
      (Keeps.mono h (fun r hr => by simp [hr]))⟩

theorem fr_pc_after (s : State) (base p p' v : BitVec 64) (hp' : p + 4#64 = p') :
    ((s.writeReg64 .x30 (base + p + 4#64)).setPC v).readReg64 .x30 = base + p' := by
  rw [← hp', ← BitVec.add_assoc]; simp

theorem fr_call_cmp_NT {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_cmp) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 160#64) (h20 : s.readReg64 .x20 = a + 864#64)
    (k : ∀ t, t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14] s t →
      t.readReg64 .x10 = bigCmpResult (bigVal N) (bigVal T) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_NT] at k ⊢
  refine big_cmp_spec base _ (a + 160#64) (a + 864#64) N T _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) ?_
  intro t hpc2 hk2 h10
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  exact k t (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 h10

theorem fr_call_cmp_TD {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_cmp) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 864#64) (h20 : s.readReg64 .x20 = a + 512#64)
    (k : ∀ t, t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14] s t →
      t.readReg64 .x10 = bigCmpResult (bigVal T) (bigVal D) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_TD] at k ⊢
  refine big_cmp_spec base _ (a + 864#64) (a + 512#64) T D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) ?_
  intro t hpc2 hk2 h10
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  exact k t (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 h10

theorem fr_call_cmp_ND {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_cmp) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 160#64) (h20 : s.readReg64 .x20 = a + 512#64)
    (k : ∀ t, t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14] s t →
      t.readReg64 .x10 = bigCmpResult (bigVal N) (bigVal D) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_ND] at k ⊢
  refine big_cmp_spec base _ (a + 160#64) (a + 512#64) N D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) ?_
  intro t hpc2 hk2 h10
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  exact k t (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 h10

theorem fr_call_bitlen_N {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_bitlen) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 160#64)
    (k : ∀ t, t.pc = base + p' → Keeps fbRoundWs s0 t → Keeps [.x30, .x10, .x11] s t →
      t.readReg64 .x10 = BitVec.ofNat 64 (bigBitLen (bigVal N)) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_N] at k ⊢
  refine big_bitlen_spec base _ (a + 160#64) N _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) ?_
  intro t hpc2 hk2 h10
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  exact k t (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 h10

theorem fr_call_bitlen_D {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_bitlen) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 512#64)
    (k : ∀ t, t.pc = base + p' → Keeps fbRoundWs s0 t → Keeps [.x30, .x10, .x11] s t →
      t.readReg64 .x10 = BitVec.ofNat 64 (bigBitLen (bigVal D)) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_D] at k ⊢
  refine big_bitlen_spec base _ (a + 512#64) D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) ?_
  intro t hpc2 hk2 h10
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  exact k t (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 h10

theorem fr_call_copy_TD {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_copy) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 864#64) (h20 : s.readReg64 .x20 = a + 512#64)
    (k : ∀ t T', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal T' = bigVal D →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_TD]
  refine big_copy_spec base _ (a + 864#64) (a + 512#64) T D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) ?_
  intro t T' hpc2 hk2 _ hv
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t T' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 hv
  rw [frMem_TD] at this
  exact this

theorem fr_call_copy_TN {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_copy) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 864#64) (h20 : s.readReg64 .x20 = a + 160#64)
    (k : ∀ t T', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal T' = bigVal N →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_TN]
  refine big_copy_spec base _ (a + 864#64) (a + 160#64) T N _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) ?_
  intro t T' hpc2 hk2 _ hv
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t T' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 hv
  rw [frMem_TN] at this
  exact this

theorem fr_call_shl_N {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (K : Nat)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_shl) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 160#64) (hK : (s.readReg64 .x20).toNat = K)
    (hK63 : K < 2 ^ 63) (hcap : bigVal N * 2 ^ K < 2 ^ 2816)
    (k : ∀ t X', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal X' = bigVal N * 2 ^ K →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc X' D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_N]
  have e20 : ∀ v pc : BitVec 64, ((s.writeReg64 .x30 v).setPC pc).readReg64 .x20 =
      s.readReg64 .x20 := fun v pc => by regs_simp []
  refine big_shl_spec base _ (a + 160#64) N _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by rw [e20, hK]; exact hK63) ?_
  intro t X' hpc2 hk2 _ hex
  rw [e20, hK] at hex
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t X' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 (hex hcap)
  rw [frMem_N] at this
  exact this

theorem fr_call_shl_D {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (K : Nat)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_shl) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 512#64) (hK : (s.readReg64 .x20).toNat = K)
    (hK63 : K < 2 ^ 63) (hcap : bigVal D * 2 ^ K < 2 ^ 2816)
    (k : ∀ t X', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal X' = bigVal D * 2 ^ K →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N X' T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_D]
  have e20 : ∀ v pc : BitVec 64, ((s.writeReg64 .x30 v).setPC pc).readReg64 .x20 =
      s.readReg64 .x20 := fun v pc => by regs_simp []
  refine big_shl_spec base _ (a + 512#64) D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by rw [e20, hK]; exact hK63) ?_
  intro t X' hpc2 hk2 _ hex
  rw [e20, hK] at hex
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t X' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 (hex hcap)
  rw [frMem_D] at this
  exact this

theorem fr_call_shl_T {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (K : Nat)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_shl) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 864#64) (hK : (s.readReg64 .x20).toNat = K)
    (hK63 : K < 2 ^ 63) (hcap : bigVal T * 2 ^ K < 2 ^ 2816)
    (k : ∀ t X', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal X' = bigVal T * 2 ^ K →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D X' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_T]
  have e20 : ∀ v pc : BitVec 64, ((s.writeReg64 .x30 v).setPC pc).readReg64 .x20 =
      s.readReg64 .x20 := fun v pc => by regs_simp []
  refine big_shl_spec base _ (a + 864#64) T _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by rw [e20, hK]; exact hK63) ?_
  intro t X' hpc2 hk2 _ hex
  rw [e20, hK] at hex
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t X' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 (hex hcap)
  rw [frMem_T] at this
  exact this

theorem fr_call_sub_NT {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_sub) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 160#64) (h20 : s.readReg64 .x20 = a + 864#64)
    (hle : bigVal T ≤ bigVal N)
    (k : ∀ t N', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14, .x15] s t → bigVal N' = bigVal N - bigVal T →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_NT]
  refine big_sub_spec base _ (a + 160#64) (a + 864#64) N T _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) (by regs_simp [h20]) hle ?_
  intro t N' hpc2 hk2 hv
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t N' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 hv
  rw [frMem_NT] at this
  exact this

theorem fr_call_shr1_T {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a p o p' : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + p) (hk : Keeps fbRoundWs s0 s)
    (hf : (stage2WordsProgram base).fetch (base + p) = some (.bl o))
    (ho : p + o = Stage2Labels.big_shr1) (hp' : p + 4#64 = p')
    (h19 : s.readReg64 .x19 = a + 864#64)
    (k : ∀ t T', t.pc = base + p' → Keeps fbRoundWs s0 t →
      Keeps [.x30, .x10, .x11, .x12, .x14] s t → bigVal T' = bigVal T / 2 →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hrun := hk.1
  refine step_bl hpc hrun hf ?_
  rw [frMem_T]
  refine big_shr1_spec base _ (a + 864#64) T _
    (by simp only [State.pc_setPC, BitVec.add_assoc, ho]) (by simp [hrun])
    (by regs_simp [h19]) ?_
  intro t T' hpc2 hk2 hv
  have hk3 := fr_keeps_after hk (by simp [fbRoundWs]) hk2
  have := k t T' (hpc2.trans (fr_pc_after s base p p' _ hp')) hk3.1 hk3.2 hv
  rw [frMem_T] at this
  exact this

end SimdJson.Stage2
