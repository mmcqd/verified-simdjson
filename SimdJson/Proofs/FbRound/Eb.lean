import SimdJson.Proofs.FbRound.Calls

/-!
# The long division: bit lengths and `eb` (`0x23d4` to the two `eb` exits)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

/-- `keeps_tac` for `Keeps fbRoundWs`. -/
syntax "fr_keeps_step" : tactic
macro_rules | `(tactic| fr_keeps_step) => `(tactic| with_reducible refine Keeps.setMem ?_)
macro_rules | `(tactic| fr_keeps_step) => `(tactic| with_reducible refine Keeps.setPC ?_)
macro_rules | `(tactic| fr_keeps_step) => `(tactic| with_reducible refine Keeps.setPState ?_)
macro_rules | `(tactic| fr_keeps_step) => `(tactic| with_reducible refine Keeps.write_xzr ?_)
macro_rules
  | `(tactic| fr_keeps_step) =>
    `(tactic| with_reducible refine Keeps.write ?_ (by simp [fbRoundWs]) (by simp))

macro "fr_keeps " h:term : tactic => `(tactic| ((repeat fr_keeps_step); exact $h))

/-- Registers a stretch of glue code and calls may write. -/
abbrev frCallWs : List Reg := [.x10, .x11, .x12, .x14, .x15, .x19, .x20, .x30]

/-- `s ≥ 0` (`0x2400`): `T = D << s`, compare `N` with `T`. -/
theorem fr_eb_pos {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (S : Nat)
    (hpc : s.pc = base + 0x2400#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (h27 : s.readReg64 .x27 = BitVec.ofNat 64 S) (hS : S < 2 ^ 63)
    (hcap : bigVal D * 2 ^ S < 2 ^ 2816)
    (k : ∀ t T', t.pc = base + 0x244c#64 → Keeps fbRoundWs s0 t → Keeps frCallWs s t →
      t.readReg64 .x10 = bigCmpResult (bigVal N) (bigVal D * 2 ^ S) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x2400
  have hf1 := stage2_fetch base fb_decode_0x2404
  have hf2 := stage2_fetch base fb_decode_0x2408
  have hf3 := stage2_fetch base fb_decode_0x240c
  have hf4 := stage2_fetch base fb_decode_0x2410
  have hf5 := stage2_fetch base fb_decode_0x2414
  have hf6 := stage2_fetch base fb_decode_0x2418
  have hf7 := stage2_fetch base fb_decode_0x241c
  have hf8 := stage2_fetch base fb_decode_0x2420
  have hf9 := stage2_fetch base fb_decode_0x2424
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine fr_call_copy_TD base a 0x2408#64 _ 0x240c#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk) hf2 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t1 T1 hpc1 hk1 hk1' hT1
  have kt1 : Keeps frCallWs s t1 :=
    Keeps.trans (by keeps_tac (Keeps.refl frCallWs s hrun)) (Keeps.mono hk1' (by simp))
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  have h27a : t1.readReg64 .x27 = BitVec.ofNat 64 S := (kt1.2.2.1 .x27 (by simp)).trans h27
  wp_step
  wp_step
  refine fr_call_shl_T base a 0x2414#64 _ 0x2418#64 sc N D T1 R s0 _ S (by simp)
    (by fr_keeps hk1) hf5 (by decide) (by decide) (by regs_simp [])
    (by regs_simp [h27a]; simp; omega) hS (by rw [hT1]; exact hcap) ?_
  intro t2 T2 hpc2 hk2 hk2' hT2
  have kt2 : Keeps frCallWs s t2 := Keeps.trans (by keeps_tac kt1) (Keeps.mono hk2' (by simp))
  have hrun2 := hk2.1
  have hsp2 : t2.sp = a := hk2.2.1.trans hsp0
  wp_step
  wp_step
  refine fr_call_cmp_NT base a 0x2420#64 _ 0x2424#64 sc N D T2 R s0 _ (by simp)
    (by fr_keeps hk2) hf8 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t3 hpc3 hk3 hk3' h10
  have kt3 : Keeps frCallWs s t3 := Keeps.trans (by keeps_tac kt2) (Keeps.mono hk3' (by simp))
  have hrun3 := hk3.1
  wp_step
  refine k _ T2 (by simp) (by fr_keeps hk3) (by keeps_tac kt3) ?_
  regs_simp [h10, hT2, hT1]

theorem fr_neg_ofInt_toNat (S : Nat) (h : S < 2 ^ 62) :
    (-BitVec.ofInt 64 (-(S : Int))).toNat = S := by
  rw [← BitVec.ofInt_neg, Int.neg_neg, fb_ofInt_toNat (S : Int) (by omega) (by omega)]
  simp

/-- `s < 0` (`0x2428`): `T = N << -s`, compare `T` with `D`. -/
theorem fr_eb_neg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (S : Nat)
    (hpc : s.pc = base + 0x2428#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (h27 : s.readReg64 .x27 = BitVec.ofInt 64 (-(S : Int))) (hS : S < 2 ^ 62)
    (hcap : bigVal N * 2 ^ S < 2 ^ 2816)
    (k : ∀ t T', t.pc = base + 0x244c#64 → Keeps fbRoundWs s0 t → Keeps frCallWs s t →
      t.readReg64 .x10 = bigCmpResult (bigVal N * 2 ^ S) (bigVal D) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x2428
  have hf1 := stage2_fetch base fb_decode_0x242c
  have hf2 := stage2_fetch base fb_decode_0x2430
  have hf3 := stage2_fetch base fb_decode_0x2434
  have hf4 := stage2_fetch base fb_decode_0x2438
  have hf5 := stage2_fetch base fb_decode_0x243c
  have hf6 := stage2_fetch base fb_decode_0x2440
  have hf7 := stage2_fetch base fb_decode_0x2444
  have hf8 := stage2_fetch base fb_decode_0x2448
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine fr_call_copy_TN base a 0x2430#64 _ 0x2434#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk) hf2 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t1 T1 hpc1 hk1 hk1' hT1
  have kt1 : Keeps frCallWs s t1 :=
    Keeps.trans (by keeps_tac (Keeps.refl frCallWs s hrun)) (Keeps.mono hk1' (by simp))
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  have h27a : t1.readReg64 .x27 = BitVec.ofInt 64 (-(S : Int)) :=
    (kt1.2.2.1 .x27 (by simp)).trans h27
  wp_step
  wp_step
  refine fr_call_shl_T base a 0x243c#64 _ 0x2440#64 sc N D T1 R s0 _ S (by simp)
    (by fr_keeps hk1) hf5 (by decide) (by decide) (by regs_simp [])
    (by regs_simp [h27a]; exact fr_neg_ofInt_toNat S hS) (by omega) (by rw [hT1]; exact hcap) ?_
  intro t2 T2 hpc2 hk2 hk2' hT2
  have kt2 : Keeps frCallWs s t2 := Keeps.trans (by keeps_tac kt1) (Keeps.mono hk2' (by simp))
  have hrun2 := hk2.1
  have hsp2 : t2.sp = a := hk2.2.1.trans hsp0
  wp_step
  wp_step
  refine fr_call_cmp_TD base a 0x2448#64 _ 0x244c#64 sc N D T2 R s0 _ (by simp)
    (by fr_keeps hk2) hf8 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t3 hpc3 hk3 hk3' h10
  have kt3 : Keeps frCallWs s t3 := Keeps.trans (by keeps_tac kt2) (Keeps.mono hk3' (by simp))
  refine k _ T2 hpc3 hk3 kt3 ?_
  rw [h10, hT2, hT1]

theorem fr_cmp_slt (x y : Nat) : (bigCmpResult x y).slt 0#64 = decide (x < y) := by
  unfold bigCmpResult
  by_cases h : x < y
  · simp [h]
  · by_cases h' : x = y
    · simp [h, h']
    · simp [h, h']

theorem fr_ofNat_sub (x y : Nat) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofInt 64 ((x : Int) - (y : Int)) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg,
    BitVec.ofInt_natCast, BitVec.ofInt_natCast]

theorem fr_ofInt_ofNat (x : Int) (h : 0 ≤ x) : BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat := by
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h]

/-- **`0x23d4` to `0x244c`**: the two bit lengths, `s`, `eb_trial = s + fe` and the aligned
    comparison: `x10 < 0` iff `below`. -/
theorem fr_eb_cmp {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (n : Nat)
    (fe : Int) (H : FrHyp n fe)
    (hpc : s.pc = base + 0x23d4#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (halign : a &&& 0xf#64 = 0#64) (hsc1 : sc 1 = BitVec.ofInt 64 fe)
    (hN : bigVal N = frNv n fe) (hD : bigVal D = frDv fe)
    (k : ∀ t T', t.pc = base + 0x244c#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x24 = BitVec.ofInt 64 fe →
      t.readReg64 .x28 = BitVec.ofInt 64 (frS0 n fe + fe) →
      (t.readReg64 .x10).slt 0#64 = frBelow n fe →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x23d4
  have hf1 := stage2_fetch base fb_decode_0x23d8
  have hf2 := stage2_fetch base fb_decode_0x23dc
  have hf3 := stage2_fetch base fb_decode_0x23e0
  have hf4 := stage2_fetch base fb_decode_0x23e4
  have hf5 := stage2_fetch base fb_decode_0x23e8
  have hf6 := stage2_fetch base fb_decode_0x23ec
  have hf7 := stage2_fetch base fb_decode_0x23f0
  have hf8 := stage2_fetch base fb_decode_0x23f4
  have hf9 := stage2_fetch base fb_decode_0x23f8
  have hf10 := stage2_fetch base fb_decode_0x23fc
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  have hbn := fr_bn H
  have hbd := fr_bd H
  have hbN : bigBitLen (frNv n fe) = SimdJson.Format.Stage2Tables.bitLength (frNv n fe) := by
    exact bigBitLen_eq_bitLength (by have := fr_Nv_pos H; omega)
  have hbD : bigBitLen (frDv fe) = SimdJson.Format.Stage2Tables.bitLength (frDv fe) := by
    exact bigBitLen_eq_bitLength (by have := fr_Dv_pos fe; omega)
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine fr_call_bitlen_N base a 0x23d8#64 _ 0x23dc#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk) hf1 (by decide) (by decide) (by regs_simp []) ?_
  intro t1 hpc1 hk1 _ h10a
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  wp_step
  wp_step
  refine fr_call_bitlen_D base a 0x23e4#64 _ 0x23e8#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk1) hf4 (by decide) (by decide) (by regs_simp []) ?_
  intro t2 hpc2 hk2 hk2' h10b
  have hrun2 := hk2.1
  have hsp2 : t2.sp = a := hk2.2.1.trans hsp0
  have h25 : t2.readReg64 .x25 =
      BitVec.ofNat 64 (SimdJson.Format.Stage2Tables.bitLength (frNv n fe)) := by
    rw [hk2'.2.2.1 .x25 (by simp)]; rw [hN] at h10a; regs_simp [h10a, hbN]
  rw [hD, hbD] at h10b
  have hs0 : frS0 n fe = (SimdJson.Format.Stage2Tables.bitLength (frNv n fe) : Int) -
      (SimdJson.Format.Stage2Tables.bitLength (frDv fe) : Int) := rfl
  have hsr := fr_S0_range H
  generalize SimdJson.Format.Stage2Tables.bitLength (frNv n fe) = bn at h25 hbn hs0
  generalize SimdJson.Format.Stage2Tables.bitLength (frDv fe) = bd at h10b hbd hs0
  unfold frMem fbSlotCells
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  rw [fr_ofNat_sub, ← BitVec.ofInt_add, fb_ofInt_slt0 _ (by omega) (by omega), ← hs0]
  have hfe1 := H.fe1
  have hfe2 := H.fe2
  by_cases hneg : frS0 n fe < 0
  · rw [if_pos (by simp [hneg])]
    refine fr_eb_neg base a sc N D T R s0 _ (-frS0 n fe).toNat (by simp) (by fr_keeps hk2) hsp0
      (by regs_simp []; rw [show (-(((-frS0 n fe).toNat : Nat) : Int)) = frS0 n fe by omega])
      (by omega)
      (by rw [hN]; exact fb_cap_lt _ 2538 (fr_cmp_cap_neg H hneg) (by omega)) ?_
    intro t T' hpc' hk' kt' h10
    refine k t T' hpc' hk' ?_ ?_ ?_
    · rw [kt'.2.2.1 .x24 (by simp)]; regs_simp []
    · rw [kt'.2.2.1 .x28 (by simp)]; regs_simp []
    · rw [h10, fr_cmp_slt, hN, hD]; unfold frBelow; rw [if_neg (by omega)]
  · rw [if_neg (by simp [hneg])]
    refine fr_eb_pos base a sc N D T R s0 _ (frS0 n fe).toNat (by simp) (by fr_keeps hk2) hsp0
      (by regs_simp []; exact fr_ofInt_ofNat _ (by omega)) (by omega)
      (by rw [hD]; exact fb_cap_lt _ 2555 (fr_cmp_cap_pos H (by omega)) (by omega)) ?_
    intro t T' hpc' hk' kt' h10
    refine k t T' hpc' hk' ?_ ?_ ?_
    · rw [kt'.2.2.1 .x24 (by simp)]; regs_simp []
    · rw [kt'.2.2.1 .x28 (by simp)]; regs_simp []
    · rw [h10, fr_cmp_slt, hN, hD]; unfold frBelow; rw [if_pos (by omega)]

theorem fr_sle0 (x : BitVec 64) : (0#64).sle x = !(x.slt 0#64) := by bv_decide

theorem fr_ofNat_toInt (c : Nat) (hc : c < 2 ^ 62) : (BitVec.ofNat 64 c).toInt = c := by
  rw [← BitVec.ofInt_natCast, fb_toInt_ofInt _ (by omega) (by omega)]

theorem fr_lit_slt (c : Nat) (x : Int) (hc : c < 2 ^ 62) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    (BitVec.ofNat 64 c).slt (BitVec.ofInt 64 x) = decide ((c : Int) < x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt,
    fb_toInt_ofInt x (by omega) (by omega), fr_ofNat_toInt c hc]

theorem fr_ofInt_sub (x y : Int) :
    BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

theorem fr_cmn_bv (v : BitVec 64) (h1 : v.slt 0x4000000000000000#64 = true)
    (h2 : (0xC000000000000000#64).slt v = true) :
    ConditionHolds .LT (addsPState64 v 1075#64) = v.slt 0xFFFFFFFFFFFFFBCD#64 := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]
  bv_decide

theorem fr_cmn_lt (x : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) :
    ConditionHolds .LT (addsPState64 (BitVec.ofInt 64 x) 1075#64) = decide (x < -1075) := by
  have ht := fb_toInt_ofInt x (by omega) (by omega)
  rw [fr_cmn_bv]
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, ht]
    have : (0xFFFFFFFFFFFFFBCD#64).toInt = -1075 := by decide
    rw [this]
  · rw [BitVec.slt_iff_toInt_lt, ht]
    have : (0x4000000000000000#64).toInt = 2 ^ 62 := by decide
    rw [this]; exact h2
  · rw [BitVec.slt_iff_toInt_lt, ht]
    have : (0xC000000000000000#64).toInt = -2 ^ 62 := by decide
    rw [this]; exact h1

/-- **`0x244c` to the `eb` exits**: decrement, `cmp x28, #1023; b.gt .Lfb_fail`,
    `cmn x28, #1075; b.lt .Lfb_ret_zero`. -/
theorem fr_eb_exit {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s0 s : State) (n : Nat) (fe : Int) (H : FrHyp n fe)
    (hpc : s.pc = base + 0x244c#64) (hk : Keeps fbRoundWs s0 s)
    (h28 : s.readReg64 .x28 = BitVec.ofInt 64 (frS0 n fe + fe))
    (h10 : (s.readReg64 .x10).slt 0#64 = frBelow n fe)
    (kfail : 1023 < frEb n fe → ∀ t, t.pc = base + 0x25a8#64 → Keeps fbRoundWs s0 t →
      Keeps [.x28] s t → SepWP (stage2WordsProgram base) tpc t P post)
    (kzero : frEb n fe < -1075 → ∀ t, t.pc = base + 0x259c#64 → Keeps fbRoundWs s0 t →
      Keeps [.x28] s t → SepWP (stage2WordsProgram base) tpc t P post)
    (knext : -1075 ≤ frEb n fe → frEb n fe ≤ 1023 → ∀ t, t.pc = base + 0x2468#64 →
      Keeps fbRoundWs s0 t → Keeps [.x28] s t → t.readReg64 .x28 = BitVec.ofInt 64 (frEb n fe) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base fb_decode_0x244c
  have hf1 := stage2_fetch base fb_decode_0x2450
  have hf2 := stage2_fetch base fb_decode_0x2454
  have hf3 := stage2_fetch base fb_decode_0x2458
  have hf4 := stage2_fetch base fb_decode_0x245c
  have hf5 := stage2_fetch base fb_decode_0x2460
  have hf6 := stage2_fetch base fb_decode_0x2464
  have hrun := hk.1
  have hr := fr_eb_range H
  have tail : ∀ t, t.pc = base + 0x2458#64 → Keeps fbRoundWs s0 t → Keeps [.x28] s t →
      t.readReg64 .x28 = BitVec.ofInt 64 (frEb n fe) →
      SepWP (stage2WordsProgram base) tpc t P post := by
    intro t hpct hkt kt h28t
    have hrunt := hkt.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fr_lit_slt 1023 _ (by omega) (by omega) (by omega)]
    by_cases hbig : 1023 < frEb n fe
    · rw [if_pos (by simp [hbig])]
      exact kfail hbig _ (by simp) (by fr_keeps hkt) (by keeps_tac kt)
    rw [if_neg (by simp [hbig])]
    wp_step
    wp_step
    rw [fr_cmn_lt _ (by omega) (by omega)]
    by_cases hsmall : frEb n fe < -1075
    · rw [if_pos (by simp [hsmall])]
      exact kzero hsmall _ (by simp) (by fr_keeps hkt) (by keeps_tac kt)
    rw [if_neg (by simp [hsmall])]
    exact knext (by omega) (by omega) _ (by simp) (by fr_keeps hkt) (by keeps_tac kt)
      (by regs_simp [h28t])
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  rw [fr_sle0, h10]
  by_cases hb : frBelow n fe = true
  · rw [if_neg (by simp [hb])]
    wp_step
    refine tail _ (by simp) (by fr_keeps hk) (by keeps_tac (Keeps.refl [.x28] s hrun)) ?_
    regs_simp [h28]
    rw [show (1#64) = BitVec.ofInt 64 1 from rfl, ← fr_ofInt_sub]
    unfold frEb; rw [if_pos hb]
  · rw [if_pos (by simp [hb])]
    refine tail _ (by simp) (by fr_keeps hk) (by keeps_tac (Keeps.refl [.x28] s hrun)) ?_
    regs_simp [h28]
    unfold frEb; rw [if_neg hb]; simp

/-- **`0x23d4` to the `eb` exits.** -/
theorem fr_eb {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State) (n : Nat)
    (fe : Int) (H : FrHyp n fe)
    (hpc : s.pc = base + 0x23d4#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (halign : a &&& 0xf#64 = 0#64) (hsc1 : sc 1 = BitVec.ofInt 64 fe)
    (hN : bigVal N = frNv n fe) (hD : bigVal D = frDv fe)
    (kfail : 1023 < frEb n fe → ∀ t T', t.pc = base + 0x25a8#64 → Keeps fbRoundWs s0 t →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post)
    (kzero : frEb n fe < -1075 → ∀ t T', t.pc = base + 0x259c#64 → Keeps fbRoundWs s0 t →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post)
    (knext : -1075 ≤ frEb n fe → frEb n fe ≤ 1023 → ∀ t T', t.pc = base + 0x2468#64 →
      Keeps fbRoundWs s0 t → t.readReg64 .x24 = BitVec.ofInt 64 fe →
      t.readReg64 .x28 = BitVec.ofInt 64 (frEb n fe) →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  refine fr_eb_cmp base a sc N D T R s0 s n fe H hpc hk hsp0 halign hsc1 hN hD ?_
  intro t T' hpct hkt h24 h28 h10
  refine fr_eb_exit base _ s0 t n fe H hpct hkt h28 h10 (fun h t' a b _ => kfail h t' T' a b)
    (fun h t' a b _ => kzero h t' T' a b) ?_
  intro h1 h2 t' a b c d
  exact knext h1 h2 t' T' a b (by rw [c.2.2.1 .x24 (by simp)]; exact h24) d

end SimdJson.Stage2
