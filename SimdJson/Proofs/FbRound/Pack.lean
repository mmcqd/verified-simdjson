import SimdJson.Proofs.FbRound.Round

/-!
# The long division: packing (`.Lfb_pack`, `0x2528`, to `.Lfb_emit` or `.Lfb_fail`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

theorem fr_bv53 (x : BitVec 64) (h : x ≤ 0x20000000000000#64) :
    x.getLsbD 53 = decide (0x20000000000000#64 ≤ x) := by bv_decide

theorem fr_bv52 (x : BitVec 64) (h : x < 0x20000000000000#64) :
    x.getLsbD 52 = decide (0x10000000000000#64 ≤ x) := by bv_decide

theorem fr_ofNat_le (q c : Nat) (hq : q < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 q ≤ BitVec.ofNat 64 c) ↔ q ≤ c := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt hc]

theorem fr_ofNat_lt (q c : Nat) (hq : q < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 q < BitVec.ofNat 64 c) ↔ q < c := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt hc]

theorem fr_bit53 (q : Nat) (hq : q ≤ 2 ^ 53) :
    (BitVec.ofNat 64 q).getLsbD 53 = decide (2 ^ 53 ≤ q) := by
  rw [fr_bv53 _ ((fr_ofNat_le q (2 ^ 53) (by omega) (by omega)).2 hq)]
  exact decide_eq_decide.mpr (fr_ofNat_le (2 ^ 53) q (by omega) (by omega))

theorem fr_bit52 (q : Nat) (hq : q < 2 ^ 53) :
    (BitVec.ofNat 64 q).getLsbD 52 = decide (2 ^ 52 ≤ q) := by
  rw [fr_bv52 _ ((fr_ofNat_lt q (2 ^ 53) (by omega) (by omega)).2 hq)]
  exact decide_eq_decide.mpr (fr_ofNat_le (2 ^ 52) q (by omega) (by omega))

theorem fr_bv_pack (x y : BitVec 64) (hx : x < 0x20000000000000#64) (hy : y < 2048#64) :
    (x &&& 18442240474082181119#64 &&& 9227875636482146303#64 ||| (y &&& 2047#64) <<< 52) =
      (x &&& 0xFFFFFFFFFFFFF#64) ||| y <<< 52 := by
  bv_decide

theorem fr_pack_val (m E : Nat) (hE2 : E ≤ 2047) :
    (BitVec.ofNat 64 m &&& 0xFFFFFFFFFFFFF#64) ||| BitVec.ofNat 64 E <<< 52 =
      BitVec.ofNat 64 (m % 2 ^ 52 + E * 2 ^ 52) := by
  have h1 : BitVec.ofNat 64 m &&& 0xFFFFFFFFFFFFF#64 = BitVec.ofNat 64 (m % 2 ^ 52) := by
    rw [show (0xFFFFFFFFFFFFF#64) = BitVec.ofNat 64 (2 ^ 52 - 1) from rfl, ← BitVec.ofNat_and,
      Nat.and_two_pow_sub_one_eq_mod]
  have h2 : BitVec.ofNat 64 E <<< 52 = BitVec.ofNat 64 (E <<< 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.shiftLeft_eq]
    omega
  rw [h1, h2, ← BitVec.ofNat_or, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftLeft_eq, Nat.add_comm]

/-- **`0x255c`**: the overflow test and the normal packing. -/
theorem fr_pack_tail {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s0 s : State) (m : Nat) (E : Int) (v : BitVec 64)
    (hm : m < 2 ^ 53) (hE1 : 1 ≤ E) (hE2 : E ≤ 2047)
    (hpc : s.pc = base + 0x255c#64) (hk : Keeps fbRoundWs s0 s)
    (h26 : s.readReg64 .x26 = BitVec.ofNat 64 m) (h25 : s.readReg64 .x25 = BitVec.ofInt 64 E)
    (h20 : s.readReg64 .x20 = v)
    (kemit : E ≤ 2046 → ∀ t, t.pc = base + 0x2570#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x14 = v ||| BitVec.ofNat 64 (m % 2 ^ 52 + E.toNat * 2 ^ 52) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kfail : 2046 < E → ∀ t, t.pc = base + 0x25a8#64 → Keeps fbRoundWs s0 t →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base fb_decode_0x255c
  have hf1 := stage2_fetch base fb_decode_0x2560
  have hf2 := stage2_fetch base fb_decode_0x2564
  have hf3 := stage2_fetch base fb_decode_0x2568
  have hf4 := stage2_fetch base fb_decode_0x256c
  have hrun := hk.1
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  rw [fr_lit_slt 2046 _ (by omega) (by omega) (by omega)]
  by_cases hov : 2046 < E
  · rw [if_pos (by simp [hov])]
    exact kfail hov _ (by simp) (by fr_keeps hk)
  rw [if_neg (by simp [hov])]
  wp_step
  wp_step
  wp_step
  refine kemit (by omega) _ (by simp) (by fr_keeps hk) ?_
  regs_simp []
  rw [fr_ofInt_ofNat E (by omega)]
  rw [fr_bv_pack _ _ ((fr_ofNat_lt m (2 ^ 53) (by omega) (by omega)).2 hm)
    ((fr_ofNat_lt _ 2048 (by omega) (by omega)).2 (by omega)),
    fr_pack_val m E.toNat (by omega), BitVec.or_comm]

theorem fr_ofInt_bne (x y : Int) (h1 : -2 ^ 62 < x) (h2 : x < 2 ^ 62) (h3 : -2 ^ 62 < y)
    (h4 : y < 2 ^ 62) : (BitVec.ofInt 64 x != BitVec.ofInt 64 y) = !decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofInt 64 x ≠ BitVec.ofInt 64 y := by
      intro e; have := congrArg BitVec.toInt e
      rw [fb_toInt_ofInt x (by omega) (by omega), fb_toInt_ofInt y (by omega) (by omega)] at this
      exact h this
    simp [h, hne]

/-- **`.Lfb_pack`**: carry, subnormal, normal, overflow, sign. -/
theorem fr_pack {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (q : Nat) (e : Int) (hq : q ≤ 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971)
    (hpc : s.pc = base + 0x2528#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h26 : s.readReg64 .x26 = BitVec.ofNat 64 q) (hsc3 : sc 3 = BitVec.ofInt 64 e)
    (kemit : ∀ bits, frPack q e = some bits → ∀ t, t.pc = base + 0x2570#64 →
      Keeps fbRoundWs s0 t → t.readReg64 .x14 = (sc 0 <<< 63) ||| BitVec.ofNat 64 bits →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post)
    (kfail : frPack q e = none → ∀ t, t.pc = base + 0x25a8#64 → Keeps fbRoundWs s0 t →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x2528
  have hf1 := stage2_fetch base fb_decode_0x252c
  have hf2 := stage2_fetch base fb_decode_0x2530
  have hf3 := stage2_fetch base fb_decode_0x2534
  have hf4 := stage2_fetch base fb_decode_0x2538
  have hf5 := stage2_fetch base fb_decode_0x253c
  have hf6 := stage2_fetch base fb_decode_0x2540
  have hf7 := stage2_fetch base fb_decode_0x2544
  have hf8 := stage2_fetch base fb_decode_0x2548
  have hf9 := stage2_fetch base fb_decode_0x254c
  have hf10 := stage2_fetch base fb_decode_0x2550
  have hf11 := stage2_fetch base fb_decode_0x2554
  have hf12 := stage2_fetch base fb_decode_0x2558
  have hf13 := stage2_fetch base fb_decode_0x255c
  have hf14 := stage2_fetch base fb_decode_0x2560
  have hf15 := stage2_fetch base fb_decode_0x2564
  have hf16 := stage2_fetch base fb_decode_0x2568
  have hf17 := stage2_fetch base fb_decode_0x256c
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  unfold frMem fbSlotCells at *
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  wp_step
  rw [fr_bit53 q hq]
  by_cases hc : 2 ^ 53 ≤ q
  · rw [if_pos (by simp [hc])]
    have hq53 : q = 2 ^ 53 := by omega
    wp_step
    wp_step
    wp_step
    refine fr_pack_tail base _ s0 _ (2 ^ 52) (e + 1076) (sc 0 <<< 63) (by omega) (by omega)
      (by omega) (by simp) (by fr_keeps hk) (by regs_simp []) ?_ (by regs_simp []) ?_ ?_
    · regs_simp []; rw [BitVec.ofInt_add]; rfl
    · intro hle t hpct hkt h14
      refine kemit ((e + 1076).toNat * 2 ^ 52) ?_ t hpct hkt ?_
      · unfold frPack; rw [if_pos hc, if_neg (by omega), show e + 1 + 1075 = e + 1076 by omega]
      · rw [h14, Nat.mod_self, Nat.zero_add]
    · intro hov t hpct hkt
      refine kfail ?_ t hpct hkt
      unfold frPack; rw [if_pos hc, if_pos (by omega)]
  · rw [if_neg (by simp [hc])]
    have normal : ∀ t, t.pc = base + 0x2558#64 → Keeps fbRoundWs s0 t →
        t.readReg64 .x26 = BitVec.ofNat 64 q → t.readReg64 .x25 = BitVec.ofInt 64 e →
        t.readReg64 .x20 = sc 0 <<< 63 → ¬ (e = -1074 ∧ q < 2 ^ 52) →
        SepWP (stage2WordsProgram base) tpc t (frMem a sc N D T R) post := by
      intro t hpct hkt h26t h25t h20t hsub
      have hrunt := hkt.1
      wp_step
      refine fr_pack_tail base _ s0 _ q (e + 1075) (sc 0 <<< 63) (by omega) (by omega)
        (by omega) (by simp) (by fr_keeps hkt) (by regs_simp [h26t]) ?_ (by regs_simp [h20t]) ?_ ?_
      · regs_simp [h25t]; rw [BitVec.ofInt_add]; rfl
      · intro hle t' hpct' hkt' h14
        refine kemit _ ?_ t' hpct' hkt' h14
        unfold frPack; rw [if_neg hc, if_neg hsub, if_neg (by omega)]
      · intro hov t' hpct' hkt'
        refine kfail ?_ t' hpct' hkt'
        unfold frPack; rw [if_neg hc, if_neg hsub, if_pos hov]
    wp_step
    wp_step
    wp_step
    rw [show (18446744073709550542#64) = BitVec.ofInt 64 (-1074) by decide,
      fr_ofInt_bne _ _ (by omega) (by omega) (by omega) (by omega)]
    by_cases hsubn : e = -1074
    · rw [if_neg (by simp [hsubn])]
      wp_step
      rw [fr_bit52 q (by omega)]
      by_cases h52 : 2 ^ 52 ≤ q
      · rw [if_pos (by simp [h52])]
        exact normal _ (by simp) (by fr_keeps hk) (by regs_simp [h26])
          (by regs_simp []; rw [hsubn]; decide) (by regs_simp []) (by omega)
      · rw [if_neg (by simp [h52])]
        wp_step
        wp_step
        refine kemit q ?_ _ (by simp) (by fr_keeps hk) (by regs_simp [h26])
        unfold frPack; rw [if_neg hc, if_pos ⟨hsubn, by omega⟩]
    · rw [if_pos (by simp [hsubn])]
      exact normal _ (by simp) (by fr_keeps hk) (by regs_simp [h26]) (by regs_simp [])
        (by regs_simp []) (by omega)

end SimdJson.Stage2
