import SimdJson.Proofs.FbRound.Align

/-!
# The long division: the 53-bit restoring division (`.Lfb_div_loop`, `0x24c8`)

At the head with bit index `i` (`bit = x27 = 2^i`): `x26 = Q · 2^(i+1)`, `N` holds `Nc` with
`Nc + Q · 2^(i+1) · D' = N'` and `Nc < D' · 2^(i+1)`, `T = D' · 2^i`. After the iteration for
`i = 0`, `x26 = N' / D'` and `N = N' % D'`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

theorem fr_or_bit (Q i : Nat) :
    BitVec.ofNat 64 (Q * 2 ^ (i + 1)) ||| BitVec.ofNat 64 (2 ^ i) =
      BitVec.ofNat 64 ((2 * Q + 1) * 2 ^ i) := by
  rw [← BitVec.ofNat_or]
  congr 1
  have h := Nat.shiftLeft_add_eq_or_of_lt (i := i + 1) (b := 2 ^ i)
    (Nat.pow_lt_pow_right (by omega) (by omega)) Q
  rw [Nat.shiftLeft_eq] at h
  rw [← h]
  rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
  ac_rfl

theorem fr_lsr_bit (i : Nat) (hi : i ≤ 52) :
    BitVec.ofNat 64 (2 ^ i) >>> 1 = BitVec.ofNat 64 (2 ^ i / 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

theorem fr_bit_eq0 (i : Nat) (hi : i ≤ 52) :
    (BitVec.ofNat 64 (2 ^ i / 2) == 0#64) = decide (i = 0) := by
  have h1 : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    rcases i with _ | i
    · rfl
    · rw [Nat.pow_succ] at this; have := Nat.two_pow_pos i; omega
  · intro h; subst h; rfl

/-- **One iteration** (`0x24c8` to the `cbnz` at `0x24f8`). -/
theorem fr_div_body {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s0 s : State)
    (Dp Np Nc Q i : Nat) (hi : i ≤ 52)
    (hpc : s.pc = base + 0x24c8#64) (hk : Keeps fbRoundWs s0 s) (hsp0 : s0.sp = a)
    (h26 : s.readReg64 .x26 = BitVec.ofNat 64 (Q * 2 ^ (i + 1)))
    (h27 : s.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i))
    (hN : bigVal N = Nc) (hD : bigVal D = Dp) (hT : bigVal T = Dp * 2 ^ i)
    (hinv : Nc + Q * 2 ^ (i + 1) * Dp = Np) (hlt : Nc < Dp * 2 ^ (i + 1))
    (k : ∀ t N' T' (Q' Nc' : Nat), t.pc = base + 0x24f8#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = BitVec.ofNat 64 (Q' * 2 ^ i) →
      t.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i / 2) →
      bigVal N' = Nc' → bigVal T' = Dp * 2 ^ i / 2 →
      Nc' + Q' * 2 ^ i * Dp = Np → Nc' < Dp * 2 ^ i →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D T' R) post) :
    SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf0 := stage2_fetch base fb_decode_0x24c8
  have hf1 := stage2_fetch base fb_decode_0x24cc
  have hf2 := stage2_fetch base fb_decode_0x24d0
  have hf3 := stage2_fetch base fb_decode_0x24d4
  have hf4 := stage2_fetch base fb_decode_0x24d8
  have hf5 := stage2_fetch base fb_decode_0x24dc
  have hf6 := stage2_fetch base fb_decode_0x24e0
  have hf7 := stage2_fetch base fb_decode_0x24e4
  have hf8 := stage2_fetch base fb_decode_0x24e8
  have hf9 := stage2_fetch base fb_decode_0x24ec
  have hf10 := stage2_fetch base fb_decode_0x24f0
  have hf11 := stage2_fetch base fb_decode_0x24f4
  have hrun := hk.1
  have hsp : s.sp = a := hk.2.1.trans hsp0
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
  -- the tail, from `1:` (`0x24ec`), shared by both paths
  have tail : ∀ t N' (Q' Nc' : Nat), t.pc = base + 0x24ec#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = BitVec.ofNat 64 (Q' * 2 ^ i) →
      t.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i) → bigVal N' = Nc' →
      Nc' + Q' * 2 ^ i * Dp = Np → Nc' < Dp * 2 ^ i →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D T R) post := by
    intro t N' Q' Nc' hpct hkt h26t h27t hN' hinv' hlt'
    have hrunt := hkt.1
    have hspt : t.sp = a := hkt.2.1.trans hsp0
    wp_step
    refine fr_call_shr1_T base a 0x24f0#64 _ 0x24f4#64 sc N' D T R s0 _ (by simp)
      (by fr_keeps hkt) hf10 (by decide) (by decide) (by regs_simp []) ?_
    intro t2 T2 hpc2 hk2 hk2' hT2
    have hrun2 := hk2.1
    have h27b : t2.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i) := by
      rw [hk2'.2.2.1 .x27 (by simp)]; regs_simp [h27t]
    have h26b : t2.readReg64 .x26 = BitVec.ofNat 64 (Q' * 2 ^ i) := by
      rw [hk2'.2.2.1 .x26 (by simp)]; regs_simp [h26t]
    wp_step
    refine k _ N' T2 Q' Nc' (by simp) (by fr_keeps hk2) (by regs_simp [h26b])
      (by regs_simp [h27b]; exact fr_lsr_bit i hi) hN' (by rw [hT2, hT]) hinv' hlt'
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine fr_call_cmp_NT base a 0x24d0#64 _ 0x24d4#64 sc N D T R s0 _ (by simp)
    (by fr_keeps hk) hf2 (by decide) (by decide) (by regs_simp []) (by regs_simp []) ?_
  intro t1 hpc1 hk1 hk1' h10
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := hk1.2.1.trans hsp0
  have h26a : t1.readReg64 .x26 = BitVec.ofNat 64 (Q * 2 ^ (i + 1)) := by
    rw [hk1'.2.2.1 .x26 (by simp)]; regs_simp [h26]
  have h27a : t1.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i) := by
    rw [hk1'.2.2.1 .x27 (by simp)]; regs_simp [h27]
  rw [hN, hT] at h10
  wp_step
  wp_step
  rw [fr_cmp_slt]
  by_cases hc : Nc < Dp * 2 ^ i
  · rw [if_pos (by simp [hc])]
    refine tail _ N (2 * Q) Nc (by simp) (by fr_keeps hk1) ?_ (by regs_simp [h27a]) hN ?_ hc
    · regs_simp [h26a]; rw [hpow]; ac_rfl
    · rw [← hinv, hpow]; ac_rfl
  · rw [if_neg (by simp [hc])]
    wp_step
    wp_step
    refine fr_call_sub_NT base a 0x24e4#64 _ 0x24e8#64 sc N D T R s0 _ (by simp)
      (by fr_keeps hk1) hf7 (by decide) (by decide) (by regs_simp []) (by regs_simp [])
      (by rw [hN, hT]; omega) ?_
    intro t2 N2 hpc2 hk2 hk2' hN2
    have hrun2 := hk2.1
    have h26b : t2.readReg64 .x26 = BitVec.ofNat 64 (Q * 2 ^ (i + 1)) := by
      rw [hk2'.2.2.1 .x26 (by simp)]; regs_simp [h26a]
    have h27b : t2.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i) := by
      rw [hk2'.2.2.1 .x27 (by simp)]; regs_simp [h27a]
    wp_step
    have e1 : (2 * Q + 1) * 2 ^ i * Dp = Q * 2 ^ (i + 1) * Dp + Dp * 2 ^ i := by
      rw [hpow, Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl
    have e2 : Dp * 2 ^ (i + 1) = Dp * 2 ^ i + Dp * 2 ^ i := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_two]
    refine tail _ N2 (2 * Q + 1) (Nc - Dp * 2 ^ i) (by simp) (by fr_keeps hk2) ?_
      (by regs_simp [h27b]) (by rw [hN2, hN, hT]) (by omega) (by omega)
    regs_simp [h26b, h27b]
    exact fr_or_bit Q i

/-- **The division loop**, from the head with bit index `i` to its exit (`0x24fc`). -/
theorem fr_div_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc D : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (Dp Np : Nat) (hDp : 0 < Dp) (hsp0 : s0.sp = a) (hD : bigVal D = Dp)
    (k : ∀ t N' T', t.pc = base + 0x24fc#64 → Keeps fbRoundWs s0 t →
      t.readReg64 .x26 = BitVec.ofNat 64 (Np / Dp) → bigVal N' = Np % Dp →
      SepWP (stage2WordsProgram base) tpc t (frMem a sc N' D T' R) post) :
    ∀ i, i ≤ 52 → ∀ (s : State) (N T : Nat → BitVec 64) (Q Nc : Nat),
      s.pc = base + 0x24c8#64 → Keeps fbRoundWs s0 s →
      s.readReg64 .x26 = BitVec.ofNat 64 (Q * 2 ^ (i + 1)) →
      s.readReg64 .x27 = BitVec.ofNat 64 (2 ^ i) →
      bigVal N = Nc → bigVal T = Dp * 2 ^ i →
      Nc + Q * 2 ^ (i + 1) * Dp = Np → Nc < Dp * 2 ^ (i + 1) →
      SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post := by
  have hf := stage2_fetch base fb_decode_0x24f8
  intro i
  induction i with
  | zero =>
    intro _ s N T Q Nc hpc hk h26 h27 hN hT hinv hlt
    refine fr_div_body base a sc N D T R s0 s Dp Np Nc Q 0 (by omega) hpc hk hsp0 h26 h27 hN hD
      hT hinv hlt ?_
    intro t N' T' Q' Nc' hpct hkt h26t h27t hN' _ hinv' hlt'
    have hrunt := hkt.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    simp only [Nat.pow_zero, Nat.mul_one] at hinv' hlt' h26t
    have hq : Np / Dp = Q' := by
      rw [← hinv', Nat.mul_comm Q' Dp, Nat.add_mul_div_left _ _ hDp, Nat.div_eq_of_lt hlt']
      simp
    have hr : Np % Dp = Nc' := by
      rw [← hinv', Nat.mul_comm Q' Dp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    exact k _ N' T' (by simp) (by fr_keeps hkt) (by regs_simp [h26t, hq]) (by rw [hN', hr])
  | succ i ih =>
    intro hi s N T Q Nc hpc hk h26 h27 hN hT hinv hlt
    refine fr_div_body base a sc N D T R s0 s Dp Np Nc Q (i + 1) hi hpc hk hsp0 h26 h27 hN hD
      hT hinv hlt ?_
    intro t N' T' Q' Nc' hpct hkt h26t h27t hN' hT' hinv' hlt'
    have hrunt := hkt.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    rw [fr_bit_eq0 (i + 1) hi, if_pos (by simp)]
    have hp : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by omega)]
    have hp2 : Dp * 2 ^ (i + 1) / 2 = Dp * 2 ^ i := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
    exact ih (by omega) _ N' T' Q' Nc' (by simp) (by fr_keeps hkt) (by regs_simp [h26t])
      (by regs_simp [h27t, hp]) hN' (by rw [hT', hp2]) hinv' hlt'

end SimdJson.Stage2
