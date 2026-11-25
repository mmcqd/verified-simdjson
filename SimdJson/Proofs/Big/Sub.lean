import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_sub`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-! ## `.Lbig_sub` -/


theorem cbnz_taken {n : Nat} (h0 : n ≠ 0) (h : n < 2 ^ 64) :
    (¬(BitVec.ofNat 64 (n + 1) - 1#64 == 0#64) = true) := by
  rw [ofNat_succ_sub_one]
  intro he
  simp only [beq_iff_eq] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega

/-- One `sbcs` step of the borrow chain, on values. -/
theorem sub_step (f g h : Nat → BitVec 64) (i : Nat) (c : Bool)
    (hrel : bigValN f i + 2 ^ (64 * i) * borrowOf c = bigValN h i + bigValN g i) :
    bigValN f (i + 1) + 2 ^ (64 * (i + 1)) * borrowOf (AddWithCarry64 (f i) (~~~g i) c).2.c
      = bigValN (u64Set h i (f i - g i - if c = true then 0#64 else 1#64)) (i + 1) +
        bigValN g (i + 1) := by
  have hs := sbc_nat (f i) (g i) c
  generalize (f i - g i - if c = true then 0#64 else 1#64) = r at *
  have hU : bigValN (u64Set h i r) (i + 1) = bigValN h i + r.toNat * 2 ^ (64 * i) := by
    rw [bigValN_succ, bigValN_congr (g := h) (fun j hj => by simp [u64Set_apply, show j ≠ i by omega])]
    simp [u64Set_apply]
  rw [hU, bigValN_succ f, bigValN_succ g]
  have e : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
  rw [e]
  generalize 2 ^ (64 * i) = P at *
  generalize 2 ^ 64 = Q at *
  generalize borrowOf (AddWithCarry64 (f i) (~~~g i) c).2.c = β' at *
  generalize borrowOf c = β at *
  generalize r.toNat = R at *
  generalize (f i).toNat = x at *
  generalize (g i).toNat = y at *
  generalize bigValN f i = F at *
  generalize bigValN h i = H at *
  generalize bigValN g i = G at *
  grind

theorem big_sub_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hnext : ∀ (s' : State) (h : Nat → BitVec 64) (c : Bool), s'.pc = s0.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s0 s' →
      bigValN f 44 + 2 ^ (64 * 44) * borrowOf c = bigValN h 44 + bigValN g 44 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 h ∗ u64Buf b 44 g ∗ R) post) :
    ∀ n i (s : State) (h : Nat → BitVec 64) (c : Bool), i + n = 44 → 0 < n →
      s.pc = base + 0x2794#64 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 n → s.readReg64 .x11 = a + BitVec.ofNat 64 (8 * i) →
      s.readReg64 .x12 = b + BitVec.ofNat 64 (8 * i) → s.pstate.c = c →
      (∀ j, i ≤ j → h j = f j) →
      bigValN f i + 2 ^ (64 * i) * borrowOf c = bigValN h i + bigValN g i →
      SepWP (machineCode base) target_pc s (u64Buf a 44 h ∗ u64Buf b 44 g ∗ R) post := by
  have hf4 := stage2_fetch base stage2_decode_0x2794
  have hf5 := stage2_fetch base stage2_decode_0x2798
  have hf6 := stage2_fetch base stage2_decode_0x279c
  have hf7 := stage2_fetch base stage2_decode_0x27a0
  have hf8 := stage2_fetch base stage2_decode_0x27a4
  have hf9 := stage2_fetch base stage2_decode_0x27a8
  have hf10 := stage2_fetch base stage2_decode_0x27ac
  intro n
  induction n with
  | zero => intro i s h c _ hn; omega
  | succ n ih =>
    intro i s h c hin _ hpc hk hx10 hx11 hx12 hc hhi hrel
    have hrun : s.status = .Running := hk.1
    refine big_step_ldr64_off (k := 0x2794#64) (a := a + BitVec.ofNat 64 (8 * i)) (v := f i) hpc hrun
      hf4 hx11 (bigBuf_load_eq (i := i) (by omega) (by rw [BitVec.add_zero]) (hhi i (Nat.le_refl _))) rfl ?_
    refine step_ldr64_post (k := 0x2798#64) (a := b + BitVec.ofNat 64 (8 * i)) (v := g i) (by simp)
      (by simp [hrun]) hf5 (by regs_simp [hx12]) (bigBuf_load2 (i := i) (by omega) rfl) rfl ?_
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    refine step_str64_post (k := 10144#64) (a := a + BitVec.ofNat 64 (8 * i))
      (v := f i - g i - if c = true then 0#64 else 1#64) (by simp) (by simp [hrun]) hf7
      (by regs_simp [hx11]) (by regs_simp []) (bigBuf_store (i := i) (by omega) rfl) rfl ?_
    intro m
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    have key := sub_step f g h i c (hrel := hrel)
    have hagree : ∀ j, i + 1 ≤ j →
        u64Set h i (f i - g i - if c = true then 0#64 else 1#64) j = f j := by
      intro j hj; simp [u64Set_apply, show j ≠ i by omega, hhi j (by omega)]
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (show ¬(¬(BitVec.ofNat 64 (0 + 1) - 1#64 == 0#64) = true) by decide)]
      refine big_step_ret (by simp) (by simp [hrun]) hf10 rfl ?_
      have hi : i = 43 := by omega
      subst hi
      refine hnext _ _ _ ?_ ?_ key
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
    · rw [if_pos (cbnz_taken hn (by omega))]
      refine ih (i + 1) _ _ _ (by omega) (by omega) (by rw [State.pc_setMem, State.pc_setPC]) ?_
        (by regs_simp [ofNat_succ_sub_one]) (by regs_simp [addr_step a 8 i])
        (by regs_simp [addr_step b 8 i]) (by simp) hagree key
      keeps_tac hk

/-- **`.Lbig_sub`** (`x19` = `a`, `x20` = `b`, two distinct buffers, `bigVal g ≤ bigVal f`):
    `a -= b`; writes only `x10`, `x11`, `x12`, `x14`, `x15` (and the flags); `b` unchanged. -/
theorem big_sub_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_sub) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a) (hx20 : s.readReg64 .x20 = b) (hle : bigVal g ≤ bigVal f)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s s' → bigVal f' = bigVal f - bigVal g →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ u64Buf b 44 g ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2784
  have hf1 := stage2_fetch base stage2_decode_0x2788
  have hf2 := stage2_fetch base stage2_decode_0x278c
  have hf3 := stage2_fetch base stage2_decode_0x2790
  change s.pc = base + 0x2784#64 at hpc
  have hloop := big_sub_loop (target_pc := target_pc) (post := post) base a b f g R s
    (fun s' h c h1 h2 h3 => hnext s' h h1 h2 (by
      have hl := bigVal_lt h
      unfold bigVal at hle hl ⊢
      cases c <;> simp only [borrowOf, Bool.false_eq_true, if_false, if_true] at h3 <;> omega))
    44 0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  wp_step
  refine hloop _ f true rfl (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun))
    (by regs_simp []) (by regs_simp [hx19]; simp) (by regs_simp [hx20]; simp) ?_
    (fun _ _ => rfl) (by simp [bigValN, borrowOf])
  simp [subsPState64]; decide

end SimdJson.Stage2
