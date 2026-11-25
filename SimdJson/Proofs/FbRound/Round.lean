import SimdJson.Proofs.FbRound.Loop

/-!
# The long division: round half to even (`0x24fc` to `.Lfb_pack`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

theorem fr_cmp_sgt (x y : Nat) : (0#64).slt (bigCmpResult x y) = decide (y < x) := by
  unfold bigCmpResult
  by_cases h : x < y
  · simp [h]; omega
  · by_cases h' : x = y
    · simp [h, h']
    · simp [h, h']; omega

theorem fr_lsb0 (q : Nat) : (BitVec.ofNat 64 q).getLsbD 0 = decide (q % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  simp

/-- **`0x24fc` to `.Lfb_pack` (`0x2528`)**: `N = 2 · rem`, compare with `D`, round. -/
theorem fr_round {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (q0 rem Dp : Nat) (hq0 : q0 < 2 ^ 53)
    (hpc : s.pc = base + 0x24fc#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (h26 : s.readReg64 .x26 = BitVec.ofNat 64 q0) (hN : bigVal N = rem) (hD : bigVal D = Dp)
    (hcap : 2 * rem < 2 ^ 2816)
    (k : ∀ t N', t.pc = base + 0x2528#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = BitVec.ofNat 64 (frQ q0 rem Dp) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x24fc
  have hf1 := stage2_fetch base fb_decode_0x2500
  have hf2 := stage2_fetch base fb_decode_0x2504
  have hf3 := stage2_fetch base fb_decode_0x2508
  have hf4 := stage2_fetch base fb_decode_0x250c
  have hf5 := stage2_fetch base fb_decode_0x2510
  have hf6 := stage2_fetch base fb_decode_0x2514
  have hf7 := stage2_fetch base fb_decode_0x2518
  have hf8 := stage2_fetch base fb_decode_0x251c
  have hf9 := stage2_fetch base fb_decode_0x2520
  have hf10 := stage2_fetch base fb_decode_0x2524
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine fr_call_shl_N base a 0x2504#64 _ 0x2508#64 sc N D T R s0 _ 1 (by simp)
    (by fr_keeps hk) hf2 (by decide) (by decide) (by regs_simp []) (by regs_simp []) (by decide)
    (by rw [hN]; omega) ?_
  intro t1 N1 hpc1 hk1 hk1' hN1
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  have h26a : t1.readReg64 .x26 = BitVec.ofNat 64 q0 := by
    rw [hk1'.2.2.1 .x26 (by simp)]; regs_simp [h26]
  wp_step
  wp_step
  refine fr_call_cmp_ND base a 0x2510#64 _ 0x2514#64 sc N1 D T R s0 _ (by simp)
    (by fr_keeps hk1) hf5 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t2 hpc2 hk2 hk2' h10
  have hrun2 := hk2.1
  have h26b : t2.readReg64 .x26 = BitVec.ofNat 64 q0 := by
    rw [hk2'.2.2.1 .x26 (by simp)]; regs_simp [h26a]
  rw [hN1, hN, hD, Nat.pow_one, Nat.mul_comm] at h10
  wp_step
  wp_step
  rw [fr_cmp_slt]
  by_cases hlt : 2 * rem < Dp
  · rw [if_pos (by simp [hlt])]
    refine k _ N1 (by simp) (by fr_keeps hk2) ?_
    regs_simp [h26b]; unfold frQ; rw [if_neg (by omega)]
  rw [if_neg (by simp [hlt])]
  wp_step
  rw [fr_cmp_sgt]
  -- `1:` (`0x2524`), `q += 1`
  have up : ∀ t, t.pc = base + 0x2524#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = BitVec.ofNat 64 q0 → frQ q0 rem Dp = q0 + 1 →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N1 D T R) post := by
    intro t hpct hkt h26t hq
    have hrunt := hkt.1
    wp_step
    exact k _ N1 (by simp) (by fr_keeps hkt) (by regs_simp [h26t, hq]; exact fb_ofNat_succ q0)
  by_cases hgt : Dp < 2 * rem
  · rw [if_pos (by simp [hgt])]
    exact up _ (by simp) (by fr_keeps hk2) (by regs_simp [h26b])
      (by unfold frQ; rw [if_pos (Or.inl hgt)])
  rw [if_neg (by simp [hgt])]
  wp_step
  rw [fr_lsb0]
  by_cases hodd : q0 % 2 = 1
  · rw [if_neg (by simp [hodd])]
    exact up _ (by simp) (by fr_keeps hk2) (by regs_simp [h26b])
      (by unfold frQ; rw [if_pos (Or.inr ⟨by omega, hodd⟩)])
  · rw [if_pos (by simp [hodd])]
    refine k _ N1 (by simp) (by fr_keeps hk2) ?_
    regs_simp [h26b]; unfold frQ; rw [if_neg (by omega)]

end SimdJson.Stage2
