import SimdJson.Proofs.FbRound.Eb

/-!
# The long division: alignment (`0x2468` to `.Lfb_div_loop`)

`exp2 = max (eb - 52) (-1074)` (saved in slot 3), `k = fe - exp2`, `N <<= k` or `D <<= -k`,
then `T = D << 52`, `q = 0`, `bit = 2^52`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

/-- Slot 3 replaced. -/
def frSet3 (sc : Nat → BitVec 64) (v : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = 3 then v else sc i

theorem fr_slot3 (a : BitVec 64) (sc : Nat → BitVec 64) (v : BitVec 64) :
    fbSlotCells a (frSet3 sc v) = (((a + 112#64) ↦₆₄ sc 0) ∗
      ((a + 120#64) ↦₆₄ sc 1) ∗ ((a + 128#64) ↦₆₄ sc 2) ∗ ((a + 136#64) ↦₆₄ v)) := rfl

theorem fr_slt_ofInt (x y : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) (h3 : -2 ^ 62 < y)
    (h4 : y < 2 ^ 62) : (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = decide (x < y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt,
    fb_toInt_ofInt x (by omega) (by omega), fb_toInt_ofInt y (by omega) (by omega)]

theorem fr_csel_exp2 (n : Nat) (fe : Int) (h1 : -1075 ≤ frEb n fe) (h2 : frEb n fe ≤ 1023) :
    (if (BitVec.ofInt 64 (frEb n fe) - 52#64).slt 18446744073709550542#64 = true
      then 18446744073709550542#64 else BitVec.ofInt 64 (frEb n fe) - 52#64) =
    BitVec.ofInt 64 (frExp2 n fe) := by
  rw [show (52#64) = BitVec.ofInt 64 52 from rfl, ← fr_ofInt_sub,
    show (18446744073709550542#64) = BitVec.ofInt 64 (-1074) by decide,
    fr_slt_ofInt _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold frExp2
  by_cases h : frEb n fe - 52 < -1074
  · simp [h]
  · simp [h]

/-- **`0x247c` to `0x24a8`**: `k = fe - exp2`; `N <<= k` or `D <<= -k`. -/
theorem fr_align_k {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (n : Nat)
    (fe : Int) (H : FrHyp n fe) (he1 : -1075 ≤ frEb n fe) (he2 : frEb n fe ≤ 1023)
    (hpc : s.pc = base + 0x247c#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (h25 : s.readReg64 .x25 = BitVec.ofInt 64 (frExp2 n fe))
    (hN : bigVal N = frNv n fe) (hD : bigVal D = frDv fe)
    (k : ∀ t N' D', t.pc = base + 0x24a8#64 → Keeps fbRoundWs s0 t →
      bigVal N' = frN' n fe → bigVal D' = frD' n fe →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D' T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x247c
  have hf1 := stage2_fetch base fb_decode_0x2480
  have hf2 := stage2_fetch base fb_decode_0x2484
  have hf3 := stage2_fetch base fb_decode_0x2488
  have hf4 := stage2_fetch base fb_decode_0x248c
  have hf5 := stage2_fetch base fb_decode_0x2490
  have hf6 := stage2_fetch base fb_decode_0x2494
  have hf7 := stage2_fetch base fb_decode_0x2498
  have hf8 := stage2_fetch base fb_decode_0x249c
  have hf9 := stage2_fetch base fb_decode_0x24a0
  have hf10 := stage2_fetch base fb_decode_0x24a4
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  have hx := fr_exp2_range he1 he2
  have hkr := fr_k_range H he1 he2
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  rw [← fr_ofInt_sub, show fe - frExp2 n fe = frK n fe from rfl]
  wp_step
  wp_step
  rw [fb_ofInt_eq0 _ (by omega) (by omega)]
  by_cases h0 : frK n fe = 0
  · rw [if_pos (by simp [h0])]
    refine k _ N D (by simp) (by fr_keeps hk) ?_ ?_
    · rw [hN]; unfold frN'; rw [h0]; simp
    · rw [hD]; unfold frD'; rw [h0]; simp
  rw [if_neg (by simp [h0])]
  wp_step
  rw [fb_ofInt_slt0 _ (by omega) (by omega)]
  by_cases hneg : frK n fe < 0
  · rw [if_pos (by simp [hneg])]
    wp_step
    wp_step
    have hT := fr_T_lt H he1 he2
    refine fr_call_shl_D base a 0x24a4#64 _ 0x24a8#64 sc N D T R s0 _ (-frK n fe).toNat (by simp)
      (by fr_keeps hk) hf10 (by decide) (by decide) (by regs_simp [hsp])
      (by regs_simp []; rw [← BitVec.ofInt_neg, fb_ofInt_toNat _ (by omega) (by omega)])
      (by omega) ?_ ?_
    · rw [hD]
      have : frD' n fe < 2 ^ 2610 :=
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 52)) hT
      exact fb_cap_lt _ 2610 this (by omega)
    intro t D' hpct hkt _ hD'
    refine k t N D' hpct hkt ?_ (by rw [hD', hD]; rfl)
    rw [hN]; unfold frN'; rw [show (frK n fe).toNat = 0 by omega]; simp
  · rw [if_neg (by simp [hneg])]
    wp_step
    wp_step
    have hN' := fr_N'_lt H he1 he2
    refine fr_call_shl_N base a 0x2494#64 _ 0x2498#64 sc N D T R s0 _ (frK n fe).toNat (by simp)
      (by fr_keeps hk) hf6 (by decide) (by decide) (by regs_simp [hsp])
      (by regs_simp []; rw [fb_ofInt_toNat _ (by omega) (by omega)])
      (by omega) (by rw [hN]; exact fb_cap_lt _ 2611 hN' (by omega)) ?_
    intro t N' hpct hkt _ hN2
    have hrunt := hkt.1
    wp_step
    refine k _ N' D (by simp) (by fr_keeps hkt) (by rw [hN2, hN]; rfl) ?_
    rw [hD]; unfold frD'; rw [show (-frK n fe).toNat = 0 by omega]; simp

/-- **`0x2468` to `0x24a8`**: `exp2`, slot 3, `k`, and the shift of `N` or `D`. -/
theorem fr_align {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (n : Nat)
    (fe : Int) (H : FrHyp n fe) (he1 : -1075 ≤ frEb n fe) (he2 : frEb n fe ≤ 1023)
    (hpc : s.pc = base + 0x2468#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe) (h28 : s.readReg64 .x28 = BitVec.ofInt 64 (frEb n fe))
    (hN : bigVal N = frNv n fe) (hD : bigVal D = frDv fe)
    (k : ∀ t N' D', t.pc = base + 0x24a8#64 → Keeps fbRoundWs s0 t →
      bigVal N' = frN' n fe → bigVal D' = frD' n fe →
      SepWP (stage2WordsProgram base) tpc t
        (frMem a (frSet3 sc (BitVec.ofInt 64 (frExp2 n fe))) N' D' T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x2468
  have hf1 := stage2_fetch base fb_decode_0x246c
  have hf2 := stage2_fetch base fb_decode_0x2470
  have hf3 := stage2_fetch base fb_decode_0x2474
  have hf4 := stage2_fetch base fb_decode_0x2478
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  wp_step
  rw [fr_csel_exp2 n fe he1 he2]
  have hx := fr_exp2_range he1 he2
  have hkr := fr_k_range H he1 he2
  unfold frMem fbSlotCells
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step
  exact fr_align_k base a (frSet3 sc (BitVec.ofInt 64 (frExp2 n fe))) N D T R s0 _ n fe H he1 he2
    (by simp) (by fr_keeps hk) hsp0 (by regs_simp [h24]) (by regs_simp []) hN hD k

/-- **`0x24a8` to `.Lfb_div_loop`**: `T = D << 52`, `q = 0`, `bit = 2^52`. -/
theorem fr_div_init {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (hpc : s.pc = base + 0x24a8#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (hcap : bigVal D * 2 ^ 52 < 2 ^ 2816)
    (k : ∀ t T', t.pc = base + 0x24c8#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = 0#64 → t.readReg64 .x27 = BitVec.ofNat 64 (2 ^ 52) →
      bigVal T' = bigVal D * 2 ^ 52 →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x24a8
  have hf1 := stage2_fetch base fb_decode_0x24ac
  have hf2 := stage2_fetch base fb_decode_0x24b0
  have hf3 := stage2_fetch base fb_decode_0x24b4
  have hf4 := stage2_fetch base fb_decode_0x24b8
  have hf5 := stage2_fetch base fb_decode_0x24bc
  have hf6 := stage2_fetch base fb_decode_0x24c0
  have hf7 := stage2_fetch base fb_decode_0x24c4
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine fr_call_copy_TD base a 0x24b0#64 _ 0x24b4#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk) hf2 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t1 T1 hpc1 hk1 _ hT1
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  wp_step
  wp_step
  refine fr_call_shl_T base a 0x24bc#64 _ 0x24c0#64 sc N D T1 R s0 _ 52 (by simp)
    (by fr_keeps hk1) hf5 (by decide) (by decide) (by regs_simp []) (by regs_simp [])
    (by decide) (by rw [hT1]; exact hcap) ?_
  intro t2 T2 hpc2 hk2 _ hT2
  have hrun2 := hk2.1
  wp_step
  wp_step
  refine k _ T2 (by simp) (by fr_keeps hk2) (by regs_simp []) (by regs_simp [])
    (by rw [hT2, hT1])

end SimdJson.Stage2
