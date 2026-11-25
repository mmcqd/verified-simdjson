import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_shl`, phase 1: the word shift
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- The words after shifting up by `ws` words. -/
def wordShift (f : Nat → BitVec 64) (ws : Nat) : Nat → BitVec 64 :=
  fun j => if ws ≤ j then f (j - ws) else 0#64

/-- The buffer once the word-shift loop has written words `> i`. -/
def wordShiftAbove (f : Nat → BitVec 64) (ws i : Nat) : Nat → BitVec 64 :=
  fun j => if i < j then wordShift f ws j else f j

theorem slt_ofNat {i w : Nat} (hi : i < 2 ^ 63) (hw : w < 2 ^ 63) :
    ((BitVec.ofNat 64 i).slt (BitVec.ofNat 64 w) = true) ↔ i < w := by
  simp only [BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]; simp; omega

theorem shl_word_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State) (ws : Nat)
    (hws : ws < 2 ^ 62) (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ s' : State, s'.pc = base + 0x26e0#64 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s' →
      s'.readReg64 .x10 = s0.readReg64 .x10 → s'.readReg64 .x11 = s0.readReg64 .x11 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 (wordShift f ws) ∗ R) post) :
    ∀ i (s : State), i < 44 → s.pc = base + 0x26c0#64 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 ws → s0.readReg64 .x10 = BitVec.ofNat 64 ws →
      s.readReg64 .x11 = s0.readReg64 .x11 →
      s.readReg64 .x12 = BitVec.ofNat 64 i →
      SepWP (machineCode base) target_pc s (u64Buf a 44 (wordShiftAbove f ws i) ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x26c0
  have hf1 := stage2_fetch base stage2_decode_0x26c4
  have hf2 := stage2_fetch base stage2_decode_0x26c8
  have hf3 := stage2_fetch base stage2_decode_0x26cc
  have hf4 := stage2_fetch base stage2_decode_0x26d0
  have hf5 := stage2_fetch base stage2_decode_0x26d4
  have hf6 := stage2_fetch base stage2_decode_0x26d8
  have hf7 := stage2_fetch base stage2_decode_0x26dc
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro s hi hpc hk hx10 hx10' hx11 hx12
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    -- the common tail from `12:` (store, decrement, branch)
    have tail : ∀ s1 : State, s1.pc = base + 0x26d4#64 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s1 →
        s1.readReg64 .x10 = BitVec.ofNat 64 ws → s1.readReg64 .x11 = s0.readReg64 .x11 →
        s1.readReg64 .x12 = BitVec.ofNat 64 i → s1.readReg64 .x15 = wordShift f ws i →
        SepWP (machineCode base) target_pc s1 (u64Buf a 44 (wordShiftAbove f ws i) ∗ R) post := by
      intro s1 hpc1 hk1 h10 h11 h12 h15
      have hrun1 : s1.status = .Running := hk1.1
      have h19' : s1.readReg64 .x19 = a := (hk1.2.2.1 .x19 (by simp)).trans hx19
      refine step_str64_reg_lsl3 (k := 0x26d4#64) (a := a) (b := BitVec.ofNat 64 i)
        (v := wordShift f ws i) hpc1 hrun1 hf5 h19' h12 h15
        (bigBuf_store (i := i) hi (by rw [lsl3_eq _ (by omega)])) rfl ?_
      intro m
      show SepWP (stage2WordsProgram base) _ _ _ _
      simp only [BitVec.reduceAdd]
      wp_step
      wp_step
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by rw [one_sle_ofNat (by decide)]; omega)]
        have hmem : u64Set (wordShiftAbove f ws 0) 0 (wordShift f ws 0) = wordShift f ws := by
          funext j; simp only [u64Set, wordShiftAbove]
          by_cases hj : j = 0
          · rw [if_pos hj, hj]
          · rw [if_neg hj, if_pos (by omega)]
        rw [hmem]
        refine hnext _ (by rw [State.pc_setMem, State.pc_setPC]) ?_ (by regs_simp [h10, hx10'])
          (by regs_simp [h11])
        keeps_tac hk1
      · rw [if_pos ((one_sle_ofNat (by omega)).2 (by omega))]
        have hmem : u64Set (wordShiftAbove f ws i) i (wordShift f ws i) =
            wordShiftAbove f ws (i - 1) := by
          funext j; simp only [u64Set, wordShiftAbove]
          by_cases hj : j = i
          · rw [if_pos hj, if_pos (by omega), hj]
          · rw [if_neg hj]
            by_cases h3 : i < j
            · rw [if_pos h3, if_pos (by omega)]
            · rw [if_neg h3, if_neg (by omega)]
        rw [hmem]
        refine ih (i - 1) (by omega) _ (by omega) (by rw [State.pc_setMem, State.pc_setPC]) ?_
          (by regs_simp [h10]) hx10' (by regs_simp [h11])
          (by regs_simp [ofNat_sub_one (show 1 ≤ i by omega)])
        keeps_tac hk1
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    by_cases hlt : i < ws
    · rw [if_pos ((slt_ofNat (by omega) (by omega)).2 hlt)]
      wp_step
      refine tail _ (by simp) ?_ (by regs_simp [hx10]) (by regs_simp [hx11]) (by regs_simp [hx12])
        (by regs_simp []; simp [wordShift, show ¬ ws ≤ i by omega])
      keeps_tac hk
    · rw [if_neg (fun h => hlt ((slt_ofNat (by omega) (by omega)).1 h))]
      have hsub : BitVec.ofNat 64 i - BitVec.ofNat 64 ws = BitVec.ofNat 64 (i - ws) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [hsub]
      refine step_ldr64_reg_lsl3 (k := 0x26c8#64) (a := a) (b := BitVec.ofNat 64 (i - ws))
        (v := wordShift f ws i) (by simp) (by simp [hrun]) hf2 (by regs_simp [h19]) (by regs_simp [])
        (bigBuf_load_eq (i := i - ws) (by omega) (by rw [lsl3_eq _ (by omega)])
          (by simp [wordShiftAbove, wordShift, show ¬ i < i - ws by omega, show ws ≤ i by omega]))
        rfl ?_
      show SepWP (stage2WordsProgram base) _ _ _ _
      simp only [BitVec.reduceAdd]
      wp_step
      refine tail _ (by simp) ?_ (by regs_simp [hx10]) (by regs_simp [hx11]) (by regs_simp [hx12])
        (by regs_simp [])
      keeps_tac hk

theorem wordShift_value (f : Nat → BitVec 64) (ws : Nat) :
    bigVal (wordShift f ws) = bigVal f * 2 ^ (64 * ws) % 2 ^ 2816 := by
  unfold bigVal
  by_cases hws : 44 ≤ ws
  · rw [bigValN_eq_zero (fun j hj => by simp [wordShift, show ¬ ws ≤ j by omega])]
    obtain ⟨k, rfl⟩ : ∃ k, ws = 44 + k := ⟨ws - 44, by omega⟩
    rw [show 64 * (44 + k) = 64 * 44 + 64 * k by omega, Nat.pow_add]
    rw [show bigValN f 44 * (2 ^ (64 * 44) * 2 ^ (64 * k)) =
      2 ^ (64 * 44) * (bigValN f 44 * 2 ^ (64 * k)) by
        rw [Nat.mul_left_comm]]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, 44 = ws + k := ⟨44 - ws, by omega⟩
    have h2816 : (2 : Nat) ^ 2816 = 2 ^ (64 * k) * 2 ^ (64 * ws) := by
      rw [← Nat.pow_add, show 64 * k + 64 * ws = 64 * 44 by omega]
    rw [h2816, hk, bigValN_add, bigValN_eq_zero (fun j hj => by simp [wordShift, show ¬ ws ≤ j by omega]),
      Nat.add_comm ws k, bigValN_add f k ws]
    have hc : bigValN (fun i => wordShift f ws (ws + i)) k = bigValN f k :=
      bigValN_congr (fun j _ => by simp [wordShift])
    rw [hc]
    have hl := bigValN_lt f k
    generalize bigValN (fun i => f (k + i)) ws = U
    generalize bigValN f k = B at *
    generalize 2 ^ (64 * k) = P at *
    have hQ0 : 0 < 2 ^ (64 * ws) := Nat.two_pow_pos _
    generalize 2 ^ (64 * ws) = Q at *
    have e : (B + P * U) * Q = B * Q + P * Q * U := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm U Q, ← Nat.mul_assoc]
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hl hQ0),
      Nat.zero_add, Nat.mul_comm]

end SimdJson.Stage2
