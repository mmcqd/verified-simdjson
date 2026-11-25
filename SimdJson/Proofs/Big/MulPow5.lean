import SimdJson.Proofs.Big.MulAdd

/-!
# `.Lbig_mul_pow5`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- Registers `.Lbig_mul_pow5` may hold changed inside (with `x30`, restored at the end). -/
abbrev pow5Regs : List Reg := [.x10, .x11, .x12, .x14, .x20, .x21, .x25, .x26]

theorem Keeps.restore {r : Reg} {ws : List Reg} {s0 s : State} (h : Keeps (r :: ws) s0 s)
    (hr : s.readReg64 r = s0.readReg64 r) : Keeps ws s0 s := by
  refine ⟨h.1, h.2.1, fun r' hr' => ?_, h.2.2.2⟩
  by_cases e : r' = r
  · subst e; exact hr
  · exact h.2.2.1 r' (by simp [e, hr'])

/-- `.Lbig_mul_pow5` from label `4:` (`mov x30, x26; ret`). -/
theorem pow5_finish {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State) (K : Nat)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s0.readReg64 .x30 →
      Keeps pow5Regs s0 s' → bigVal f' = bigVal f * 5 ^ K % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post)
    (s : State) (h : Nat → BitVec 64) (hpc : s.pc = base + 0x2678#64)
    (hk : Keeps (.x30 :: pow5Regs) s0 s) (hx26 : s.readReg64 .x26 = s0.readReg64 .x30)
    (hv : bigVal h = bigVal f * 5 ^ K % 2 ^ 2816) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 h ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2678
  have hf1 := stage2_fetch base stage2_decode_0x267c
  have hrun : s.status = .Running := hk.1
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine big_step_ret (by simp) (by simp [hrun]) hf1 rfl ?_
  refine hnext _ _ ?_ ?_ hv
  · rw [State.pc_setPC]; regs_simp [hx26]
  · refine Keeps.restore (r := .x30) ?_ (by regs_simp [hx26])
    keeps_tac hk

theorem five_pow_step (j : Nat) (hj : j < 27) :
    BitVec.ofNat 64 (5 ^ j) + BitVec.ofNat 64 (5 ^ j) <<< 2 = BitVec.ofNat 64 (5 ^ (j + 1)) := by
  have hb : 5 ^ j ≤ 5 ^ 26 := Nat.pow_le_pow_right (by decide) (by omega)
  have h26 : (5 : Nat) ^ 26 < 2 ^ 62 := by decide
  have e : (5 : Nat) ^ (j + 1) = 5 ^ j * 5 := Nat.pow_succ ..
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  generalize 5 ^ j = P at *
  omega

/-- `.Lbig_mul_pow5` from label `3:` (the `·5` loop, then the last `bl .Lbig_mul_add`). -/
theorem pow5_tail {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State) (K : Nat)
    (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s0.readReg64 .x30 →
      Keeps pow5Regs s0 s' → bigVal f' = bigVal f * 5 ^ K % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    ∀ t j (s : State) (h : Nat → BitVec 64), 1 ≤ t → j + t < 27 → s.pc = base + 0x2664#64 →
      Keeps (.x30 :: pow5Regs) s0 s → s.readReg64 .x26 = s0.readReg64 .x30 →
      s.readReg64 .x25 = BitVec.ofNat 64 t → s.readReg64 .x20 = BitVec.ofNat 64 (5 ^ j) →
      bigVal h * 5 ^ (j + t) % 2 ^ 2816 = bigVal f * 5 ^ K % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s (u64Buf a 44 h ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2664
  have hf1 := stage2_fetch base stage2_decode_0x2668
  have hf2 := stage2_fetch base stage2_decode_0x266c
  have hf3 := stage2_fetch base stage2_decode_0x2670
  have hf4 := stage2_fetch base stage2_decode_0x2674
  intro t
  induction t with
  | zero => intro j s h ht; omega
  | succ t ih =>
    intro j s h _ hjt hpc hk hx26 hx25 hx20 hv
    have hrun : s.status = .Running := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    wp_step
    rw [five_pow_step j (by omega)]
    by_cases ht : t = 0
    · subst ht
      rw [if_neg (by decide)]
      wp_step
      refine step_bl (by simp) (by simp [hrun]) hf4 ?_
      have hk1 : Keeps (.x30 :: pow5Regs) s0
          (((((((s.writeReg64 (Reg.gpr 20#5) (BitVec.ofNat 64 (5 ^ (j + 1)))).writeReg64 (Reg.gpr 25#5)
            0#64).writeReg64 (Reg.gpr 21#5) 0#64).setPState (subsPState64 1#64 1#64)).setPC
            (base + 9844#64)).writeReg64 Reg.x30 (base + 9844#64 + 4#64)).setPC
            (base + 9844#64 + -112#64)) := by keeps_tac hk
      have hpcm : base + 9844#64 + -112#64 = base + Stage2Labels.big_mul_add := by
        rw [BitVec.add_assoc]; rfl
      have hx19' := (hk1.2.2.1 .x19 (by simp)).trans hx19
      refine big_mul_add_spec base _ a h R (by rw [State.pc_setPC, hpcm]) hk1.1 hx19' ?_
      intro s' f' hpc' hk' hv' _
      refine pow5_finish base a f R s0 K hnext s' f' ?_ ?_ ?_ ?_
      · rw [hpc']; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      · exact hk1.trans (hk'.mono (by simp))
      · rw [hk'.2.2.1 .x26 (by simp)]; regs_simp [hx26]
      · have h5 : 5 ^ (j + 1) < 18446744073709551616 :=
          Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show j + 1 ≤ 26 by omega))
            (by decide)
        rw [hv']; regs_simp []; simpa [Nat.mod_eq_of_lt h5] using hv
    · rw [if_pos ((ofNat_succ_ne_one (by omega)).2 ht)]
      refine ih (j + 1) _ h (by omega) (by omega) (by simp) ?_ (by regs_simp [hx26])
        (by regs_simp [ofNat_succ_sub_one]) (by regs_simp []) (by rw [show j + 1 + t = j + (t + 1) by omega]; exact hv)
      keeps_tac hk

/-- `.Lbig_mul_pow5` from label `1:` (the `·5^27` loop and what follows). -/
theorem pow5_outer {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State) (K : Nat)
    (hK : K < 2 ^ 64) (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s0.readReg64 .x30 →
      Keeps pow5Regs s0 s' → bigVal f' = bigVal f * 5 ^ K % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    ∀ r (s : State) (h : Nat → BitVec 64), r ≤ K → s.pc = base + 0x2634#64 →
      Keeps (.x30 :: pow5Regs) s0 s → s.readReg64 .x26 = s0.readReg64 .x30 →
      s.readReg64 .x25 = BitVec.ofNat 64 r →
      bigVal h * 5 ^ r % 2 ^ 2816 = bigVal f * 5 ^ K % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s (u64Buf a 44 h ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2634
  have hf1 := stage2_fetch base stage2_decode_0x2638
  have hf2 := stage2_fetch base stage2_decode_0x263c
  have hf3 := stage2_fetch base stage2_decode_0x2640
  have hf4 := stage2_fetch base stage2_decode_0x2644
  have hf5 := stage2_fetch base stage2_decode_0x2648
  have hf6 := stage2_fetch base stage2_decode_0x264c
  have hf7 := stage2_fetch base stage2_decode_0x2650
  have hf8 := stage2_fetch base stage2_decode_0x2654
  have hf9 := stage2_fetch base stage2_decode_0x2658
  have hf10 := stage2_fetch base stage2_decode_0x265c
  have hf11 := stage2_fetch base stage2_decode_0x2660
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro s h hrK hpc hk hx26 hx25 hv
    have hrun : s.status = .Running := hk.1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    by_cases hr : r < 27
    · rw [if_pos (by simp [BitVec.ult]; omega)]
      wp_step
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos (by decide)]
        have hl := bigVal_lt h
        rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hl] at hv
        exact pow5_finish base a f R s0 K hnext _ h (by simp) (by keeps_tac hk)
          (by regs_simp [hx26]) hv
      · rw [if_neg (by
          simp only [beq_iff_eq]; intro he; have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega)]
        wp_step
        refine pow5_tail base a f R s0 K hx19 hnext r 0 _ h (by omega) (by omega) (by simp)
          ?_ (by regs_simp [hx26]) (by regs_simp [hx25]) (by regs_simp []; try rfl)
          (by rw [Nat.zero_add]; exact hv)
        keeps_tac hk
    · rw [if_neg (by simp [BitVec.ult]; omega)]
      wp_step
      wp_step
      wp_step
      wp_step
      wp_step
      refine step_bl (by simp) (by simp [hrun]) hf7 ?_
      have hk1 : Keeps (.x30 :: pow5Regs) s0
          ((((((s.writeReg64 (Reg.gpr 20#5) 7450580596923828125#64).writeReg64 (Reg.gpr 21#5)
            0#64).setPState (subsPState64 (BitVec.ofNat 64 r) 27#64)).setPC
            (base + 9808#64)).writeReg64 Reg.x30 (base + 9808#64 + 4#64)).setPC
            (base + 9808#64 + -76#64)) := by keeps_tac hk
      have hpcm : base + 9808#64 + -76#64 = base + Stage2Labels.big_mul_add := by
        rw [BitVec.add_assoc]; rfl
      have hx19' := (hk1.2.2.1 .x19 (by simp)).trans hx19
      refine big_mul_add_spec base _ a h R (by rw [State.pc_setPC, hpcm]) hk1.1 hx19' ?_
      intro s' f' hpc' hk' hv' _
      have hk2 := hk1.trans (hk'.mono (by simp))
      have hrun' : s'.status = .Running := hk'.1
      have hpc2 : s'.pc = base + 9812#64 := by
        rw [hpc']; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have h26 : s'.readReg64 .x26 = s0.readReg64 .x30 := by
        rw [hk'.2.2.1 .x26 (by simp)]; regs_simp [hx26]
      have h25 : s'.readReg64 .x25 = BitVec.ofNat 64 r := by
        rw [hk'.2.2.1 .x25 (by simp)]; regs_simp [hx25]
      have hlit : (7450580596923828125#64 : BitVec 64).toNat = 5 ^ 27 := by decide
      have hv2 : bigVal f' * 5 ^ (r - 27) % 2 ^ 2816 = bigVal f * 5 ^ K % 2 ^ 2816 := by
        generalize (2 : Nat) ^ 2816 = Q at hv hv' ⊢
        have e : 5 ^ r = 5 ^ 27 * 5 ^ (r - 27) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [e] at hv
        rw [hv']
        regs_simp []
        rw [hlit, ← hv, BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero, Nat.mod_mul_mod,
          Nat.mul_assoc]
      clear hv' hpc' hk'
      wp_step
      wp_step
      refine ih (r - 27) (by omega) _ f' (by omega) (by simp) ?_ (by regs_simp [h26]) ?_ hv2
      · keeps_tac hk2
      · regs_simp [h25]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega

/-- **`.Lbig_mul_pow5`** (`x19` = the buffer, `x25 = k`): multiplies by `5^k`; the buffer becomes
    `bigVal f · 5^k mod 2^2816` (exactly `bigVal f · 5^k` when that is `< 2^2816`). Writes only
    `x10`, `x11`, `x12`, `x14`, `x20`, `x21`, `x25`, `x26` (and the flags); `x30` is saved in `x26`
    around the inner `bl .Lbig_mul_add` and restored, so it is unchanged at the return. -/
theorem big_mul_pow5_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_mul_pow5) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x20, .x21, .x25, .x26] s s' →
      bigVal f' = bigVal f * 5 ^ (s.readReg64 .x25).toNat % 2 ^ 2816 →
      (bigVal f * 5 ^ (s.readReg64 .x25).toNat < 2 ^ 2816 →
        bigVal f' = bigVal f * 5 ^ (s.readReg64 .x25).toNat) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2630
  change s.pc = base + 0x2630#64 at hpc
  have hloop := pow5_outer (target_pc := target_pc) (post := post) base a f R s
    (s.readReg64 .x25).toNat (s.readReg64 .x25).isLt hx19
    (fun s' f' h1 h2 h3 => hnext s' f' h1 h2 h3 (fun hlt => by rw [h3, Nat.mod_eq_of_lt hlt]))
    (s.readReg64 .x25).toNat
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  exact hloop _ f (Nat.le_refl _) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    (by regs_simp []; simp) rfl

end SimdJson.Stage2
