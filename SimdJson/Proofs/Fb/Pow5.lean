import SimdJson.Proofs.Fb.Chunk

/-!
# Exact fallback: `.Lfb_apply_pow5` (`N *= 5^e` or `D *= 5^-e`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

theorem fb_slot1 (a : BitVec 64) (sc : Nat → BitVec 64) (v : BitVec 64) :
    fbSlotCells a (fun i => if i = 1 then v else sc i) = (((a + 112#64) ↦₆₄ sc 0) ∗
      ((a + 120#64) ↦₆₄ v) ∗ ((a + 128#64) ↦₆₄ sc 2) ∗ ((a + 136#64) ↦₆₄ sc 3)) := rfl

theorem fb_pow5_1093 : 5 ^ 1093 < 2 ^ 2816 := by decide +kernel

theorem fb_ofInt_eq0 (x : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    (BitVec.ofInt 64 x == 0#64) = decide (x = 0) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toInt h
    rw [fb_toInt_ofInt x (by omega) (by omega)] at this; simpa using this
  · intro h; subst h; rfl

theorem fb_ofInt_slt0 (x : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    (BitVec.ofInt 64 x).slt 0#64 = decide (x < 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt,
    fb_toInt_ofInt x (by omega) (by omega)]
  exact Iff.rfl

theorem fb_ofInt_toNat (x : Int) (h1 : 0 ≤ x) (h2 : x < 2 ^ 62) :
    (BitVec.ofInt 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h1 (by omega)]

/-- **`.Lfb_apply_pow5`** (`0x23a8`): `shift2 = e` saved; `N = n · 5^e` or `D = 5^-e`. -/
theorem fb_apply_pow5 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D : Nat → BitVec 64) (R : SepProp) (s : State) (n : Nat) (fe : Int)
    (hpc : s.pc = base + 0x23a8#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe) (hfe1 : -1093 ≤ fe) (hfe2 : fe ≤ 309)
    (hN : bigVal N = n) (hD : bigVal D = 1) (hcap : n * 5 ^ fe.toNat < 2 ^ 2816)
    (k : ∀ t N' D', t.pc = base + 0x23d4#64 →
      Keeps [.x10, .x11, .x12, .x14, .x19, .x20, .x21, .x25, .x26, .x30] s t →
      bigVal N' = n * 5 ^ fe.toNat → bigVal D' = 5 ^ (-fe).toNat →
      SepWP (stage2WordsProgram base) tpc t
        (fbSlotCells a (fun i => if i = 1 then BitVec.ofInt 64 fe else sc i) ∗
          (u64Buf (a + 160#64) 44 N' ∗ (u64Buf (a + 512#64) 44 D' ∗ R))) post) :
    SepWP (stage2WordsProgram base) tpc s
      (fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ R))) post := by
  have hf0 := stage2_fetch base fb_decode_0x23a8
  have hf1 := stage2_fetch base fb_decode_0x23ac
  have hf2 := stage2_fetch base fb_decode_0x23b0
  have hf3 := stage2_fetch base fb_decode_0x23b4
  have hf4 := stage2_fetch base fb_decode_0x23b8
  have hf5 := stage2_fetch base fb_decode_0x23bc
  have hf6 := stage2_fetch base fb_decode_0x23c0
  have hf7 := stage2_fetch base fb_decode_0x23c4
  have hf8 := stage2_fetch base fb_decode_0x23c8
  have hf9 := stage2_fetch base fb_decode_0x23cc
  have hf10 := stage2_fetch base fb_decode_0x23d0
  have hk0 := Keeps.refl [.x10, .x11, .x12, .x14, .x19, .x20, .x21, .x25, .x26, .x30] s hrun
  rw [fb_slot1] at k
  unfold fbSlotCells
  show SepWP (stage2WordsProgram base) _ _ _ _
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step
  wp_step
  wp_step
  rw [fb_ofInt_eq0 fe (by omega) (by omega)]
  by_cases h0 : fe = 0
  · rw [if_pos (by simp [h0])]
    subst h0
    exact k _ N D (by simp) (by keeps_tac hk0) (by simp [hN]) (by simp [hD])
  rw [if_neg (by simp [h0])]
  wp_step
  rw [fb_ofInt_slt0 fe (by omega) (by omega)]
  by_cases hneg : fe < 0
  · rw [if_pos (by simp [hneg])]
    have hD' : (-fe).toNat ≤ 1093 := by omega
    wp_step
    wp_step
    rw [sepConj_left_comm (u64Buf (a + 160#64) 44 N), sepConj_left_comm _ (u64Buf (a + 512#64) 44 D)]
    refine step_bl (by simp) (by simp [hrun]) hf10 ?_
    refine big_mul_pow5_spec base _ (a + 512#64) D _
      (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun])
      (by regs_simp [hsp]) ?_
    intro t2 D2 hpc2 hk2 _ hex
    have hpc2' : t2.pc = base + 0x23d4#64 := by
      rw [hpc2]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hD2 : bigVal D2 = 5 ^ (-fe).toNat := by
      have hp : 5 ^ (-fe).toNat ≤ 5 ^ 1093 := Nat.pow_le_pow_right (by omega) hD'
      rw [hex ?_]
      · regs_simp []; rw [← BitVec.ofInt_neg, fb_ofInt_toNat (-fe) (by omega) (by omega), hD]; simp
      · regs_simp []; rw [← BitVec.ofInt_neg, fb_ofInt_toNat (-fe) (by omega) (by omega), hD]
        have := fb_pow5_1093; omega
    rw [sepConj_left_comm (u64Buf (a + 512#64) 44 D2),
      sepConj_left_comm (u64Buf (a + 512#64) 44 D2) (u64Buf (a + 160#64) 44 N)]
    refine k _ N D2 hpc2' ?_ (by rw [hN, show fe.toNat = 0 by omega]; simp) hD2
    refine Keeps.trans ?_ (Keeps.mono hk2 (by simp))
    keeps_tac hk0
  · rw [if_neg (by simp [hneg])]
    wp_step
    wp_step
    rw [sepConj_left_comm]
    refine step_bl (by simp) (by simp [hrun]) hf6 ?_
    refine big_mul_pow5_spec base _ (a + 160#64) N _
      (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun])
      (by regs_simp [hsp]) ?_
    intro t2 N2 hpc2 hk2 _ hex
    have hpc2' : t2.pc = base + 0x23c4#64 := by
      rw [hpc2]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hN2 : bigVal N2 = n * 5 ^ fe.toNat := by
      rw [hex ?_]
      · regs_simp []; rw [fb_ofInt_toNat fe (by omega) (by omega), hN]
      · regs_simp []; rw [fb_ofInt_toNat fe (by omega) (by omega), hN]; exact hcap
    rw [sepConj_left_comm]
    have hrun2 := hk2.1
    wp_step
    refine k _ N2 D (by simp) ?_ hN2 (by rw [hD, show (-fe).toNat = 0 by omega])
    refine Keeps.setPC ?_
    refine Keeps.trans ?_ (Keeps.mono hk2 (by simp))
    keeps_tac hk0

end SimdJson.Stage2
