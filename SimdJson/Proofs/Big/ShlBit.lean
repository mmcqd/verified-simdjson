import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_shl`, phase 2: the bit shift
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- Word `j` after shifting the whole buffer up by `bs` bits (`1 ≤ bs ≤ 63`). -/
def shlWord (g : Nat → BitVec 64) (bs j : Nat) : BitVec 64 :=
  if j = 0 then g 0 <<< bs else (g j <<< bs) ||| (g (j - 1) >>> (64 - bs))

/-- The buffer once the bit-shift loop has written words `> i`. -/
def shlAbove (g : Nat → BitVec 64) (bs i : Nat) : Nat → BitVec 64 :=
  fun j => if i < j then shlWord g bs j else g j

theorem shl_bit_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (g : Nat → BitVec 64) (R : SepProp) (s0 : State) (bs : Nat)
    (hbs1 : 1 ≤ bs) (hbs : bs < 64) (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ s' : State, s'.pc = base + 0x2714#64 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s' →
      s'.readReg64 .x11 = BitVec.ofNat 64 bs →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 (shlAbove g bs 0) ∗ R) post) :
    ∀ i (s : State), 1 ≤ i → i < 44 → s.pc = base + 0x26f0#64 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 (64 - bs) → s.readReg64 .x11 = BitVec.ofNat 64 bs →
      s.readReg64 .x12 = BitVec.ofNat 64 i →
      SepWP (machineCode base) target_pc s (u64Buf a 44 (shlAbove g bs i) ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x26f0
  have hf1 := stage2_fetch base stage2_decode_0x26f4
  have hf2 := stage2_fetch base stage2_decode_0x26f8
  have hf3 := stage2_fetch base stage2_decode_0x26fc
  have hf4 := stage2_fetch base stage2_decode_0x2700
  have hf5 := stage2_fetch base stage2_decode_0x2704
  have hf6 := stage2_fetch base stage2_decode_0x2708
  have hf7 := stage2_fetch base stage2_decode_0x270c
  have hf8 := stage2_fetch base stage2_decode_0x2710
  have hb1 : (BitVec.ofNat 64 bs).toNat % 64 = bs := by simp; omega
  have hb2 : (BitVec.ofNat 64 (64 - bs)).toNat % 64 = 64 - bs := by simp; omega
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro s hi hi44 hpc hk hx10 hx11 hx12
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    refine step_ldr64_reg_lsl3 (k := 0x26f0#64) (v := g i) hpc hrun hf0 h19 hx12
      (bigBuf_load_eq (i := i) hi44 (by rw [lsl3_eq _ (by omega)])
        (by simp [shlAbove])) rfl ?_
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    rw [ofNat_sub_one hi]
    refine step_ldr64_reg_lsl3 (k := 0x26f8#64) (a := a) (b := BitVec.ofNat 64 (i - 1))
      (v := g (i - 1)) (by simp) (by simp [hrun]) hf2 (by regs_simp [h19]) (by regs_simp [])
      (bigBuf_load_eq (i := i - 1) (by omega) (by rw [lsl3_eq _ (by omega)])
        (by simp [shlAbove]; omega)) rfl ?_
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    try rw [hb1, hb2]
    have hw : (g i <<< bs ||| g (i - 1) >>> (64 - bs)) = shlWord g bs i := by
      simp [shlWord, show i ≠ 0 by omega]
    rw [hw]
    refine step_str64_reg_lsl3 (k := 0x2708#64) (a := a) (b := BitVec.ofNat 64 i)
      (v := shlWord g bs i) (by simp) (by simp [hrun]) hf6 (by regs_simp [h19]) (by regs_simp [hx12])
      (by regs_simp []) (bigBuf_store (i := i) hi44 (by rw [lsl3_eq _ (by omega)])) rfl ?_
    intro m
    have hmem : u64Set (shlAbove g bs i) i (shlWord g bs i) = shlAbove g bs (i - 1) := by
      funext j; simp only [u64Set, shlAbove]
      by_cases hj : j = i
      · rw [if_pos hj, if_pos (by omega), hj]
      · rw [if_neg hj]
        by_cases h3 : i < j
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    rw [hmem]
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    by_cases hn : i' = 0
    · subst hn
      rw [if_neg (by decide)]
      refine hnext _ (by rw [State.pc_setMem, State.pc_setPC]) ?_ (by regs_simp [hx11])
      keeps_tac hk
    · rw [if_pos ((ofNat_succ_ne_one (by omega)).2 hn)]
      refine ih i' (by omega) _ (by omega) (by omega) (by rw [State.pc_setMem, State.pc_setPC]) ?_
        (by regs_simp [hx10]) (by regs_simp [hx11]) (by regs_simp [ofNat_succ_sub_one])
      keeps_tac hk

end SimdJson.Stage2
