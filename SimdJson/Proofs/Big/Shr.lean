import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_shr1`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-! ## `.Lbig_shr1` -/

/-- Word `j` after the shift: `extr` of words `j + 1` and `j` by one bit. -/
def shr1Word (f : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  BitVec.truncate 64 ((f (j + 1) ++ f j) >>> 1)

/-- The buffer once the loop has shifted words `< i`. -/
def shrBelow (f : Nat → BitVec 64) (i : Nat) : Nat → BitVec 64 :=
  fun j => if j < i then shr1Word f j else f j

theorem big_shr1_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ s' : State, s'.pc = base + 0x2744#64 → Keeps [.x10, .x11, .x12, .x14] s0 s' →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 (shrBelow f 43) ∗ R) post) :
    ∀ n i (s : State), i + n = 43 → 0 < n → s.pc = base + 0x2728#64 →
      Keeps [.x10, .x11, .x12, .x14] s0 s → s.readReg64 .x10 = BitVec.ofNat 64 i →
      SepWP (machineCode base) target_pc s (u64Buf a 44 (shrBelow f i) ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2728
  have hf1 := stage2_fetch base stage2_decode_0x272c
  have hf2 := stage2_fetch base stage2_decode_0x2730
  have hf3 := stage2_fetch base stage2_decode_0x2734
  have hf4 := stage2_fetch base stage2_decode_0x2738
  have hf5 := stage2_fetch base stage2_decode_0x273c
  have hf6 := stage2_fetch base stage2_decode_0x2740
  intro n
  induction n with
  | zero => intro i s _ h; omega
  | succ n ih =>
    intro i s hin _ hpc hk hx10
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    have hA : a + BitVec.ofNat 64 i <<< 3 = a + BitVec.ofNat 64 (8 * i) := by
      rw [lsl3_eq _ (by omega)]
    refine step_ldp64_off0 (k := 10028#64) (a := a + BitVec.ofNat 64 (8 * i)) (v1 := f i)
      (v2 := f (i + 1)) (by simp) (by simp [hrun]) hf1 (by regs_simp [hA])
      (bigBuf_load_eq (i := i) (by omega) rfl (by simp [shrBelow]))
      (bigBuf_load_eq (i := i + 1) (by omega) (by rw [addr_step])
        (by simp only [shrBelow]; rw [if_neg (by omega)])) rfl ?_
    simp only [BitVec.reduceAdd]
    wp_step
    refine step_str64_off (k := 10036#64) (a := a + BitVec.ofNat 64 (8 * i)) (imm := 0#64)
      (v := BitVec.truncate 64 ((f (i + 1) ++ f i) >>> 1)) (by simp) (by simp [hrun]) hf3 (by regs_simp []) (by regs_simp [])
      (bigBuf_store (i := i) (by omega) (by rw [BitVec.add_zero])) rfl ?_
    intro m
    have hmem : u64Set (shrBelow f i) i (BitVec.truncate 64 ((f (i + 1) ++ f i) >>> 1)) =
        shrBelow f (i + 1) := by
      funext j; simp only [u64Set, shrBelow]
      by_cases h1 : j = i
      · rw [if_pos h1, if_pos (by omega), h1]; rfl
      · rw [if_neg h1]
        by_cases h3 : j < i
        · rw [if_pos h3, if_pos (by omega)]
        · rw [if_neg h3, if_neg (by omega)]
    rw [hmem]
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [← BitVec.ofNat_add]
    rw [hi1]
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by simp [BitVec.ult]; omega)]
      have hi : i + 1 = 43 := by omega
      rw [hi]
      refine hnext _ (by rw [State.pc_setMem, State.pc_setPC]) ?_
      keeps_tac hk
    · rw [if_pos (by simp [BitVec.ult]; omega)]
      refine ih (i + 1) _ (by omega) (by omega) (by rw [State.pc_setMem, State.pc_setPC]) ?_
        (by regs_simp [])
      keeps_tac hk

theorem extr1_toNat (x y : BitVec 64) :
    (BitVec.truncate 64 ((y ++ x) >>> 1)).toNat = x.toNat / 2 + y.toNat % 2 * 2 ^ 63 := by
  have h : BitVec.truncate 64 ((y ++ x) >>> 1) = (x >>> 1) + (y <<< 63) := by bv_decide
  rw [h, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hx := x.isLt
  have hy := y.isLt
  generalize x.toNat = X at *
  generalize y.toNat = Y at *
  omega

theorem shr1_value (f : Nat → BitVec 64) :
    bigVal (u64Set (shrBelow f 43) 43 (f 43 >>> 1)) = bigVal f / 2 := by
  generalize hG : u64Set (shrBelow f 43) 43 (f 43 >>> 1) = G
  have hGj : ∀ j, j < 43 → (G j).toNat = (f j).toNat / 2 + (f (j + 1)).toNat % 2 * 2 ^ 63 := by
    intro j hj
    rw [← hG]
    simp only [u64Set, shrBelow, if_neg (show j ≠ 43 by omega), if_pos hj, shr1Word]
    exact extr1_toNat _ _
  have hG43 : (G 43).toNat = (f 43).toNat / 2 := by
    rw [← hG]; simp [u64Set, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have claim : ∀ n, n ≤ 43 →
      2 * bigValN G n + (f 0).toNat % 2 = bigValN f n + 2 ^ (64 * n) * ((f n).toNat % 2) := by
    intro n
    induction n with
    | zero => simp [bigValN]
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      rw [bigValN_succ, bigValN_succ, hGj n (by omega)]
      have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
      rw [e]
      have hd := Nat.div_add_mod (f n).toNat 2
      generalize 2 ^ (64 * n) = P at *
      generalize (f n).toNat = w at *
      generalize (f (n + 1)).toNat = w1 at *
      generalize bigValN G n = B at *
      generalize bigValN f n = Bf at *
      generalize w / 2 = q at *
      generalize w % 2 = r at *
      grind
  have h43 := claim 43 (by omega)
  have hlast : 2 * bigVal G + (f 0).toNat % 2 = bigVal f := by
    unfold bigVal
    rw [bigValN_succ G 43, bigValN_succ f 43, hG43]
    have hd := Nat.div_add_mod (f 43).toNat 2
    generalize 2 ^ (64 * 43) = P at *
    generalize (f 43).toNat = w at *
    generalize bigValN G 43 = B at *
    generalize bigValN f 43 = Bf at *
    generalize w / 2 = q at *
    generalize w % 2 = r at *
    grind
  omega

/-- **`.Lbig_shr1`** (`x19` = the buffer): halves the value (rounding down); writes only `x10`,
    `x11`, `x12`, `x14` (and the flags). -/
theorem big_shr1_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_shr1) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14] s s' → bigVal f' = bigVal f / 2 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2724
  have hf1 := stage2_fetch base stage2_decode_0x2744
  have hf2 := stage2_fetch base stage2_decode_0x2748
  have hf3 := stage2_fetch base stage2_decode_0x274c
  have hf4 := stage2_fetch base stage2_decode_0x2750
  change s.pc = base + 0x2724#64 at hpc
  have hloop := big_shr1_loop (target_pc := target_pc) (post := post) base a f R s hx19 ?_ 43 0
  · have h0 : shrBelow f 0 = f := by funext j; simp [shrBelow]
    rw [h0] at hloop
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    exact hloop _ rfl (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
  intro s1 hpc1 hk1
  have hrun1 : s1.status = .Running := hk1.1
  have h19 : s1.readReg64 .x19 = a := (hk1.2.2.1 .x19 (by simp)).trans hx19
  refine big_step_ldr64_off (k := 0x2744#64) (v := f 43) hpc1 hrun1 hf1 h19
    (bigBuf_load_eq (i := 43) (by omega) rfl (by simp [shrBelow])) rfl ?_
  show SepWP (stage2WordsProgram base) _ _ _ _
  simp only [BitVec.reduceAdd]
  wp_step
  refine step_str64_off (k := 10060#64) (a := a) (imm := 344#64) (v := f 43 >>> 1)
    (by simp) (by simp [hrun1]) hf3 (by regs_simp [h19]) (by regs_simp [])
    (bigBuf_store (i := 43) (by omega) rfl) rfl ?_
  intro m
  refine big_step_ret (by simp) (by simp [hrun1]) hf4 rfl ?_
  refine hnext _ _ ?_ ?_ (shr1_value f)
  · rw [State.pc_setPC]; regs_simp []; exact hk1.2.2.1 (.gpr 30#5) (by simp)
  · keeps_tac hk1

end SimdJson.Stage2
