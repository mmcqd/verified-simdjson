import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_mul_add`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- One multiply-accumulate step (`mul`, `umulh`, `adds`, `adc`):
    `x · M + c = lo + 2^64 · hi'`. -/
theorem mac_nat (x M c : BitVec 64) :
    x.toNat * M.toNat + c.toNat = (x * M + c).toNat + 2 ^ 64 *
      (BitVec.truncate 64 ((BitVec.zeroExtend 128 x * BitVec.zeroExtend 128 M) >>> 64) +
        if (AddWithCarry64 (x * M) c false).snd.c = true then 1#64 else 0#64).toNat := by
  have hw := awc_nat (x * M) c false
  have hx := x.isLt
  have hM := M.isLt
  have hc := c.isLt
  have hP : x.toNat * M.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hr := (AddWithCarry64 (x * M) c false).1.isLt
  have hhi : (BitVec.truncate 64 ((BitVec.zeroExtend 128 x * BitVec.zeroExtend 128 M) >>> 64)).toNat
      = x.toNat * M.toNat / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := M.toNat) (by omega),
      Nat.shiftRight_eq_div_pow]
    generalize x.toNat * M.toNat = P at *
    omega
  rw [BitVec.toNat_add, BitVec.toNat_add, hhi, BitVec.toNat_mul]
  rw [BitVec.toNat_mul] at hw
  generalize (AddWithCarry64 (x * M) c false).1.toNat = r at *
  generalize (AddWithCarry64 (x * M) c false).2.c = k at *
  generalize x.toNat * M.toNat = P at *
  generalize c.toNat = C at *
  cases k <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.toNat_ofNat] at hw ⊢ <;> omega

theorem mac_step (f h : Nat → BitVec 64) (i m c0 : Nat) (lo c hi : BitVec 64)
    (hrel : bigValN h i + 2 ^ (64 * i) * c.toNat = bigValN f i * m + c0)
    (hmac : (f i).toNat * m + c.toNat = lo.toNat + 2 ^ 64 * hi.toNat) :
    bigValN (u64Set h i lo) (i + 1) + 2 ^ (64 * (i + 1)) * hi.toNat = bigValN f (i + 1) * m + c0 := by
  have hU : bigValN (u64Set h i lo) (i + 1) = bigValN h i + lo.toNat * 2 ^ (64 * i) := by
    rw [bigValN_succ, bigValN_congr (g := h) (fun j hj => by simp [u64Set_apply, show j ≠ i by omega])]
    simp [u64Set_apply]
  rw [hU, bigValN_succ f]
  have e : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
  rw [e]
  generalize 2 ^ (64 * i) = P at *
  generalize 2 ^ 64 = Q at *
  generalize lo.toNat = L at *
  generalize hi.toNat = H at *
  generalize c.toNat = C at *
  generalize (f i).toNat = x at *
  generalize bigValN f i = F at *
  generalize bigValN h i = B at *
  grind

theorem big_mul_add_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (m c0 : Nat) (R : SepProp) (s0 : State)
    (hx19 : s0.readReg64 .x19 = a) (hm : (s0.readReg64 .x20).toNat = m)
    (hnext : ∀ (s' : State) (h : Nat → BitVec 64) (c : BitVec 64), s'.pc = s0.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x21] s0 s' →
      bigValN h 44 + 2 ^ (64 * 44) * c.toNat = bigValN f 44 * m + c0 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 h ∗ R) post) :
    ∀ n i (s : State) (h : Nat → BitVec 64) (c : BitVec 64), i + n = 44 → 0 < n →
      s.pc = base + 0x2608#64 → Keeps [.x10, .x11, .x12, .x14, .x21] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 i → s.readReg64 .x21 = c →
      (∀ j, i ≤ j → h j = f j) →
      bigValN h i + 2 ^ (64 * i) * c.toNat = bigValN f i * m + c0 →
      SepWP (machineCode base) target_pc s (u64Buf a 44 h ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2608
  have hf1 := stage2_fetch base stage2_decode_0x260c
  have hf2 := stage2_fetch base stage2_decode_0x2610
  have hf3 := stage2_fetch base stage2_decode_0x2614
  have hf4 := stage2_fetch base stage2_decode_0x2618
  have hf5 := stage2_fetch base stage2_decode_0x261c
  have hf6 := stage2_fetch base stage2_decode_0x2620
  have hf7 := stage2_fetch base stage2_decode_0x2624
  have hf8 := stage2_fetch base stage2_decode_0x2628
  have hf9 := stage2_fetch base stage2_decode_0x262c
  intro n
  induction n with
  | zero => intro i s h c _ hn; omega
  | succ n ih =>
    intro i s h c hin _ hpc hk hx10 hx21 hhi hrel
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    have h20 : s.readReg64 .x20 = s0.readReg64 .x20 := hk.2.2.1 .x20 (by simp)
    generalize s0.readReg64 .x20 = M at *
    refine step_ldr64_reg_lsl3 (k := 0x2608#64) (v := f i) hpc hrun hf0 h19 hx10
      (bigBuf_load_eq (i := i) (by omega) (by rw [lsl3_eq _ (by omega)]) (hhi i (Nat.le_refl _))) rfl ?_
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    wp_step
    have hmac := mac_nat (f i) M c
    generalize hLo : f i * M + c = lo at *
    generalize hHi : (BitVec.truncate 64 ((BitVec.zeroExtend 128 (f i) * BitVec.zeroExtend 128 M) >>> 64) +
        if (AddWithCarry64 (f i * M) c false).snd.c = true then 1#64 else 0#64) = hi at *
    rw [hm] at hmac
    have key := mac_step f h i m c0 lo c hi hrel hmac
    refine step_str64_reg_lsl3 (k := 9756#64) (a := a) (b := BitVec.ofNat 64 i) (v := lo)
      (by simp) (by simp [hrun]) hf5 (by regs_simp [h19]) (by regs_simp [hx10]) (by regs_simp [])
      (bigBuf_store (i := i) (by omega) (by rw [lsl3_eq _ (by omega)])) rfl ?_
    intro m'
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [← BitVec.ofNat_add]
    rw [hi1]
    have hagree : ∀ j, i + 1 ≤ j → u64Set h i lo j = f j := by
      intro j hj; simp [u64Set_apply, show j ≠ i by omega, hhi j (by omega)]
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by simp [BitVec.ult]; omega)]
      refine big_step_ret (by simp) (by simp [hrun]) hf9 rfl ?_
      have hi : i = 43 := by omega
      subst hi
      refine hnext _ _ _ ?_ ?_ key
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
    · rw [if_pos (by simp [BitVec.ult]; omega)]
      refine ih (i + 1) _ _ _ (by omega) (by omega) (by rw [State.pc_setMem, State.pc_setPC]) ?_
        (by regs_simp []) (by regs_simp []) hagree key
      keeps_tac hk

/-- **`.Lbig_mul_add`** (`x19` = the buffer, `x20 = m`, `x21 = c`): the buffer becomes
    `(bigVal f · m + c) mod 2^2816` (exactly `bigVal f · m + c` when that is `< 2^2816`); writes
    only `x10`, `x11`, `x12`, `x14`, `x21` (and the flags). -/
theorem big_mul_add_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_mul_add) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x21] s s' →
      bigVal f' = (bigVal f * (s.readReg64 .x20).toNat + (s.readReg64 .x21).toNat) % 2 ^ 2816 →
      (bigVal f * (s.readReg64 .x20).toNat + (s.readReg64 .x21).toNat < 2 ^ 2816 →
        bigVal f' = bigVal f * (s.readReg64 .x20).toNat + (s.readReg64 .x21).toNat) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2604
  change s.pc = base + 0x2604#64 at hpc
  have hloop := big_mul_add_loop (target_pc := target_pc) (post := post) base a f
    (s.readReg64 .x20).toNat (s.readReg64 .x21).toNat R s hx19 rfl
    (fun s' h c h1 h2 h3 => by
      have hB := bigVal_lt h
      have hmod : bigVal h = (bigVal f * (s.readReg64 .x20).toNat + (s.readReg64 .x21).toNat) %
          2 ^ 2816 := by
        unfold bigVal at hB ⊢
        rw [← h3]
        generalize bigValN h 44 = B at *
        generalize (2 : Nat) ^ (64 * 44) = Q at *
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB]
      refine hnext s' h h1 h2 hmod (fun hlt => by rw [hmod, Nat.mod_eq_of_lt hlt]))
    44 0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine hloop _ f (s.readReg64 .x21) rfl (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun))
    (by regs_simp []) (by regs_simp []) (fun _ _ => rfl) (by simp [bigValN])

end SimdJson.Stage2
