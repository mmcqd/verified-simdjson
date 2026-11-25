import SimdJson.Proofs.Big.ShlWord
import SimdJson.Proofs.Big.ShlVal

/-!
# `.Lbig_shl`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- `.Lbig_shl` from label `2:` (the bit shift by `bs = x11`, then `ret`). -/
theorem shl_phase2 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (g : Nat → BitVec 64) (R : SepProp) (s0 : State) (bs : Nat)
    (hbs : bs < 64) (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (g' : Nat → BitVec 64), s'.pc = s0.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s0 s' → bigVal g' = bigVal g * 2 ^ bs % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 g' ∗ R) post)
    (s : State) (hpc : s.pc = base + 0x26e0#64) (hk : Keeps [.x10, .x11, .x12, .x14, .x15] s0 s)
    (hx11 : s.readReg64 .x11 = BitVec.ofNat 64 bs) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x26e0
  have hf1 := stage2_fetch base stage2_decode_0x26e4
  have hf2 := stage2_fetch base stage2_decode_0x26e8
  have hf3 := stage2_fetch base stage2_decode_0x26ec
  have hf4 := stage2_fetch base stage2_decode_0x2714
  have hf5 := stage2_fetch base stage2_decode_0x2718
  have hf6 := stage2_fetch base stage2_decode_0x271c
  have hf7 := stage2_fetch base stage2_decode_0x2720
  have hrun : s.status = .Running := hk.1
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  have hret : ∀ s1 : State, s1.pc = base + 10016#64 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s1 →
      ∀ g1 : Nat → BitVec 64, bigVal g1 = bigVal g * 2 ^ bs % 2 ^ 2816 →
      SepWP (stage2WordsProgram base) target_pc s1 (u64Buf a 44 g1 ∗ R) post := by
    intro s1 hpc1 hk1 g1 hv
    refine big_step_ret hpc1 hk1.1 hf7 rfl ?_
    refine hnext _ _ ?_ ?_ hv
    · rw [State.pc_setPC]; exact hk1.2.2.1 (.gpr 30#5) (by simp)
    · keeps_tac hk1
  by_cases hb0 : bs = 0
  · subst hb0
    rw [if_pos (by decide)]
    refine hret _ (by simp) (by keeps_tac hk) g ?_
    rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (bigVal_lt g)]
  · rw [if_neg (by
      simp only [beq_iff_eq]; intro he; have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega)]
    wp_step
    wp_step
    wp_step
    have hsub : (64#64 : BitVec 64) - BitVec.ofNat 64 bs = BitVec.ofNat 64 (64 - bs) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hx19' : s0.readReg64 .x19 = a := hx19
    refine shl_bit_loop base a g R s0 bs (by omega) hbs hx19 ?_ 43 _ (by omega) (by omega)
      (by simp) ?_ (by regs_simp [hx11, hsub]) (by regs_simp [hx11]) (by regs_simp [])
    · intro s2 hpc2 hk2 h11
      have hrun2 : s2.status = .Running := hk2.1
      have h19 : s2.readReg64 .x19 = a := (hk2.2.2.1 .x19 (by simp)).trans hx19
      refine big_step_ldr64_off (k := 0x2714#64) (a := a) (v := g 0) hpc2 hrun2 hf4 h19
        (bigBuf_load_eq (i := 0) (by omega) (by simp) (by simp [shlAbove])) rfl ?_
      show SepWP (stage2WordsProgram base) _ _ _ _
      simp only [BitVec.reduceAdd]
      wp_step
      have hb1 : (BitVec.ofNat 64 bs).toNat % 64 = bs := by simp; omega
      rw [hb1]
      have hw : g 0 <<< bs = shlWord g bs 0 := by simp [shlWord]
      rw [hw]
      refine step_str64_off (k := 10012#64) (a := a) (imm := 0#64) (v := shlWord g bs 0)
        (by simp) (by simp [hrun2]) hf6 (by regs_simp [h19]) (by regs_simp [])
        (bigBuf_store (i := 0) (by omega) (by simp)) rfl ?_
      intro m
      refine hret _ (by rw [State.pc_setMem, State.pc_setPC]; rfl) ?_ _ (shl_value g bs (by omega) hbs)
      keeps_tac hk2
    · keeps_tac hk

theorem ushr6_eq (X : BitVec 64) : X >>> 6 = BitVec.ofNat 64 (X.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := X.isLt; omega

theorem and63_eq (X : BitVec 64) : X &&& 63#64 = BitVec.ofNat 64 (X.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **`.Lbig_shl`** (`x19` = the buffer, `x20 = k < 2^63`): shifts left by `k` bits (word shift,
    then bit shift); the buffer becomes `bigVal f · 2^k mod 2^2816` (exactly `bigVal f · 2^k`
    when that is `< 2^2816`). Writes only `x10`, `x11`, `x12`, `x14`, `x15` (and the flags). -/
theorem big_shl_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_shl) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a) (hk63 : (s.readReg64 .x20).toNat < 2 ^ 63)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s s' →
      bigVal f' = bigVal f * 2 ^ (s.readReg64 .x20).toNat % 2 ^ 2816 →
      (bigVal f * 2 ^ (s.readReg64 .x20).toNat < 2 ^ 2816 →
        bigVal f' = bigVal f * 2 ^ (s.readReg64 .x20).toNat) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x26b0
  have hf1 := stage2_fetch base stage2_decode_0x26b4
  have hf2 := stage2_fetch base stage2_decode_0x26b8
  have hf3 := stage2_fetch base stage2_decode_0x26bc
  change s.pc = base + 0x26b0#64 at hpc
  generalize hK : (s.readReg64 .x20).toNat = K at hnext hk63
  have hX : s.readReg64 (Reg.gpr 20#5) = BitVec.ofNat 64 K := by
    rw [← hK]; apply BitVec.eq_of_toNat_eq; simp
  -- the final value from the two phases
  have hval : ∀ g' : Nat → BitVec 64,
      bigVal g' = bigVal (wordShift f (K / 64)) * 2 ^ (K % 64) % 2 ^ 2816 →
      bigVal g' = bigVal f * 2 ^ K % 2 ^ 2816 := by
    intro g' hg
    have e : 2 ^ K = 2 ^ (64 * (K / 64)) * 2 ^ (K % 64) := by
      rw [← Nat.pow_add, show 64 * (K / 64) + K % 64 = K by omega]
    rw [wordShift_value] at hg
    rw [hg, e]
    generalize (2 : Nat) ^ 2816 = Q
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
  have hfin : ∀ s' f', s'.pc = s.readReg64 .x30 → Keeps [.x10, .x11, .x12, .x14, .x15] s s' →
      bigVal f' = bigVal (wordShift f (K / 64)) * 2 ^ (K % 64) % 2 ^ 2816 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post := by
    intro s' f' h1 h2 h3
    have h4 := hval f' h3
    exact hnext s' f' h1 h2 h4 (fun hlt => by rw [h4, Nat.mod_eq_of_lt hlt])
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  rw [ushr6_eq, and63_eq]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show K < 2 ^ 64 by omega)]
  by_cases hw0 : K / 64 = 0
  · rw [if_pos (by rw [hw0]; decide)]
    have h0 : wordShift f 0 = f := by funext j; simp [wordShift]
    refine shl_phase2 base a f R s (K % 64) (by omega) hx19 ?_ _ (by simp)
      (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    intro s' g' h1 h2 h3
    exact hfin s' g' h1 h2 (by rw [hw0, h0]; exact h3)
  · rw [if_neg (by
      simp only [beq_iff_eq]; intro he; have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega)]
    wp_step
    rw [u64Buf_congr a 44 f (wordShiftAbove f (K / 64) 43)
      (fun j hj => by simp [wordShiftAbove, show ¬ 43 < j by omega])]
    refine shl_word_loop base a f R _ (K / 64) (by omega) (by regs_simp [hx19]) ?_ 43 _ (by omega)
      (by simp) (Keeps.refl _ _ (by simp [hrun])) (by regs_simp []) (by regs_simp []) rfl
      (by regs_simp [])
    intro s' h1 h2 h3 h4
    refine shl_phase2 base a _ R s (K % 64) (by omega) hx19 hfin s' h1 ?_ (by rw [h4]; regs_simp [])
    refine Keeps.trans ?_ h2
    keeps_tac (Keeps.refl _ s hrun)

end SimdJson.Stage2
