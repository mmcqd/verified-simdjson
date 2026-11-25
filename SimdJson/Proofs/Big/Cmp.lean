import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_cmp` and `.Lbig_bitlen`

Both scan from the most significant word down and exit at the first word that decides.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-! ## Pure facts -/

/-- If `f` and `g` agree above word `i` and `f i < g i`, then `f < g`. -/
theorem bigValN_lt_of_top {f g : Nat → BitVec 64} {i n : Nat} (hi : i < n)
    (heq : ∀ j, i < j → j < n → f j = g j) (hlt : (f i).toNat < (g i).toNat) :
    bigValN f n < bigValN g n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
  rw [bigValN_add f, bigValN_add g]
  have hU : bigValN (fun j => f (i + 1 + j)) k = bigValN (fun j => g (i + 1 + j)) k :=
    bigValN_congr (fun j hj => heq _ (by omega) (by omega))
  rw [hU, bigValN_succ, bigValN_succ]
  have hl := bigValN_lt f i
  generalize bigValN (fun j => g (i + 1 + j)) k = U
  generalize bigValN f i = A at *
  generalize bigValN g i = B
  generalize (f i).toNat = x at *
  generalize (g i).toNat = y at *
  generalize 2 ^ (64 * i) = P at *
  generalize 2 ^ (64 * (i + 1)) = Q
  have : x * P + P ≤ y * P := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  omega

/-- If word `i` is the highest non-zero word, the value has `64 i + bitLength (f i)` bits. -/
theorem bigVal_log2_top {f : Nat → BitVec 64} {i : Nat} (hi : i < 44)
    (hz : ∀ j, i < j → j < 44 → f j = 0#64) (hne : f i ≠ 0#64) :
    bigVal f ≠ 0 ∧ Nat.log2 (bigVal f) = 64 * i + Nat.log2 (f i).toNat := by
  have hv : bigVal f = bigValN f i + (f i).toNat * 2 ^ (64 * i) := by
    unfold bigVal
    rw [bigValN_top_zero (n := i + 1) (by omega) (fun j h1 h2 => hz j (by omega) h2), bigValN_succ]
  have hx : (f i).toNat ≠ 0 := by
    intro h; apply hne; apply BitVec.eq_of_toNat_eq; simpa using h
  have hl := bigValN_lt f i
  have h1 := Nat.log2_self_le hx
  have h2 := Nat.lt_log2_self (n := (f i).toNat)
  rw [hv]
  generalize bigValN f i = A at *
  generalize (f i).toNat = x at *
  generalize Nat.log2 x = L at *
  have e1 : 2 ^ (64 * i + L) = 2 ^ (64 * i) * 2 ^ L := Nat.pow_add _ _ _
  have e2 : 2 ^ (64 * i + L + 1) = 2 ^ (64 * i) * 2 ^ (L + 1) := by
    rw [Nat.add_assoc, Nat.pow_add]
  have hP : 0 < 2 ^ (64 * i) := Nat.two_pow_pos _
  generalize 2 ^ (64 * i) = P at *
  have m1 : P * 2 ^ L ≤ x * P := by rw [Nat.mul_comm x]; exact Nat.mul_le_mul_left _ h1
  have m2 : x * P + P ≤ P * 2 ^ (L + 1) := by
    rw [Nat.mul_comm P, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h2
  have m3 : 0 < x * P := Nat.mul_pos (by omega) hP
  refine ⟨by omega, ?_⟩
  rw [Nat.log2_eq_iff (by omega), e1, e2]
  omega

/-- Counting leading zeros: `64 - clz v` is the number of bits of a non-zero `v`. -/
theorem countLeadingZeros_loop (v : BitVec 64) :
    ∀ k, k ≤ 64 → v.toNat < 2 ^ k →
      countLeadingZeros.loop v k = if v.toNat = 0 then 64 else 63 - Nat.log2 v.toNat := by
  intro k
  induction k with
  | zero =>
    intro _ h
    simp only [countLeadingZeros.loop]
    rw [if_pos (by simpa using h)]
  | succ k ih =>
    intro hk h
    simp only [countLeadingZeros.loop]
    have ht := Nat.testBit_eq_decide_div_mod_eq (x := v.toNat) (i := k)
    have hd : v.toNat / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rw [Nat.pow_succ] at h; omega
    by_cases hb : v.getLsbD k = true
    · rw [if_pos hb]
      rw [BitVec.getLsbD, ht] at hb
      have h1 : v.toNat / 2 ^ k = 1 := by
        have := of_decide_eq_true hb
        generalize v.toNat / 2 ^ k = q at *
        omega
      have hge : 2 ^ k ≤ v.toNat := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).1 (show 1 ≤ v.toNat / 2 ^ k by omega)
        simpa using this
      have hne : v.toNat ≠ 0 := by have := Nat.two_pow_pos k; omega
      rw [if_neg hne, (Nat.log2_eq_iff hne).2 ⟨hge, h⟩]
      try omega
    · rw [if_neg hb]
      rw [BitVec.getLsbD, ht] at hb
      have h0 : v.toNat / 2 ^ k = 0 := by
        have : ¬ (v.toNat / 2 ^ k % 2 = 1) := fun e => hb (decide_eq_true e)
        generalize v.toNat / 2 ^ k = q at *
        omega
      exact ih (by omega) ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).1 h0)

theorem countLeadingZeros_eq (v : BitVec 64) (hv : v ≠ 0#64) :
    countLeadingZeros v = 63 - Nat.log2 v.toNat ∧ Nat.log2 v.toNat < 64 := by
  have hne : v.toNat ≠ 0 := by
    intro h; apply hv; apply BitVec.eq_of_toNat_eq; simpa using h
  have hlt : Nat.log2 v.toNat < 64 := (Nat.log2_lt hne).2 v.isLt
  refine ⟨?_, hlt⟩
  unfold countLeadingZeros
  rw [countLeadingZeros_loop v 64 (Nat.le_refl _) v.isLt, if_neg hne]

/-! ## `.Lbig_cmp` -/

/-- What `.Lbig_cmp` returns for values `x`, `y`: `-1`, `0` or `+1`. -/
def bigCmpResult (x y : Nat) : BitVec 64 :=
  if x < y then -1#64 else if x = y then 0#64 else 1#64

theorem big_cmp_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hx19 : s0.readReg64 .x19 = a) (hx20 : s0.readReg64 .x20 = b)
    (hnext : ∀ s' : State, s'.pc = s0.readReg64 .x30 → Keeps [.x10, .x11, .x12, .x14] s0 s' →
      s'.readReg64 .x10 = bigCmpResult (bigVal f) (bigVal g) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post) :
    ∀ i (s : State), i < 44 → s.pc = base + 0x2758#64 → Keeps [.x10, .x11, .x12, .x14] s0 s →
      s.readReg64 .x11 = BitVec.ofNat 64 i → (∀ j, i < j → j < 44 → f j = g j) →
      SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2758
  have hf1 := stage2_fetch base stage2_decode_0x275c
  have hf2 := stage2_fetch base stage2_decode_0x2760
  have hf3 := stage2_fetch base stage2_decode_0x2764
  have hf4 := stage2_fetch base stage2_decode_0x2768
  have hf5 := stage2_fetch base stage2_decode_0x276c
  have hf6 := stage2_fetch base stage2_decode_0x2770
  have hf7 := stage2_fetch base stage2_decode_0x2774
  have hf8 := stage2_fetch base stage2_decode_0x2778
  have hf9 := stage2_fetch base stage2_decode_0x277c
  have hf10 := stage2_fetch base stage2_decode_0x2780
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro s hi hpc hk hx11 heq
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    have h20 : s.readReg64 .x20 = b := (hk.2.2.1 .x20 (by simp)).trans hx20
    refine step_ldr64_reg_lsl3 (k := 0x2758#64) hpc hrun hf0 h19 hx11
      (bigBuf_load (i := i) hi (by rw [lsl3_eq _ (by omega)])) rfl ?_
    refine step_ldr64_reg_lsl3 (k := 0x275c#64) (a := b) (b := BitVec.ofNat 64 i) (by simp)
      (by simp [hrun]) hf1 (by regs_simp [h20])
      (by regs_simp [hx11]) (bigBuf_load2 (i := i) hi (by rw [lsl3_eq _ (by omega)])) rfl ?_
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    by_cases hne : f i = g i
    · rw [if_neg (by simp [hne])]
      wp_step
      wp_step
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by rw [one_sle_ofNat (by decide)]; omega)]
        wp_step
        refine big_step_ret (by simp) (by simp [hrun]) hf7 rfl ?_
        refine hnext _ ?_ ?_ ?_
        · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
        · keeps_tac hk
        · regs_simp []
          have hall : ∀ j, j < 44 → f j = g j := fun j hj => by
            by_cases h0 : j = 0
            · subst h0; exact hne
            · exact heq j (by omega) hj
          have hv : bigVal f = bigVal g := bigValN_congr hall
          unfold bigCmpResult
          rw [if_neg (by omega), if_pos hv]
      · rw [if_pos ((one_sle_ofNat (by omega)).2 (by omega))]
        refine ih (i - 1) (by omega) _ (by omega) ?_ ?_ ?_ ?_
        · rw [State.pc_setPC]
        · keeps_tac hk
        · regs_simp [ofNat_sub_one (show 1 ≤ i by omega)]
        · intro j h1 h2
          by_cases hj : j = i
          · subst hj; exact hne
          · exact heq j (by omega) h2
    · rw [if_pos (by simpa using hne)]
      wp_step
      wp_step
      refine big_step_ret (by simp) (by simp [hrun]) hf10 rfl ?_
      refine hnext _ ?_ ?_ ?_
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
      · regs_simp []
        have hne' : (f i).toNat ≠ (g i).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
        unfold bigCmpResult bigVal
        by_cases hlt : (f i).toNat < (g i).toNat
        · have := bigValN_lt_of_top (n := 44) hi heq hlt
          rw [if_neg (by simp [BitVec.ult]; omega), if_pos this]; decide
        · have hgt : (g i).toNat < (f i).toNat := by omega
          have := bigValN_lt_of_top (n := 44) hi (fun j h1 h2 => (heq j h1 h2).symm) hgt
          rw [if_pos (by simp [BitVec.ult]; omega), if_neg (by simp [BitVec.ule]; omega),
            if_neg (by omega), if_neg (by omega)]

/-- **`.Lbig_cmp`** (`x19` = `a`, `x20` = `b`, two distinct buffers): `x10 = -1, 0, +1` as
    `bigVal f <, =, > bigVal g`; writes only `x10`, `x11`, `x12`, `x14` (and the flags); both
    buffers unchanged. -/
theorem big_cmp_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_cmp) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a) (hx20 : s.readReg64 .x20 = b)
    (hnext : ∀ s' : State, s'.pc = s.readReg64 .x30 → Keeps [.x10, .x11, .x12, .x14] s s' →
      s'.readReg64 .x10 = bigCmpResult (bigVal f) (bigVal g) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2754
  change s.pc = base + 0x2754#64 at hpc
  have hloop := big_cmp_loop (target_pc := target_pc) (post := post) base a b f g R s hx19 hx20
    hnext 43
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  exact hloop _ (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    (fun j h1 h2 => by omega)

/-! ## `.Lbig_bitlen` -/

/-- The number of bits of `n` (`0` for `0`; `Stage2Tables.bitLength n` otherwise). -/
def bigBitLen (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

theorem bigBitLen_eq_bitLength {n : Nat} (h : n ≠ 0) :
    bigBitLen n = SimdJson.Format.Stage2Tables.bitLength n := by
  simp [bigBitLen, h, SimdJson.Format.Stage2Tables.bitLength]

theorem big_bitlen_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hx19 : s0.readReg64 .x19 = a)
    (hnext : ∀ s' : State, s'.pc = s0.readReg64 .x30 → Keeps [.x10, .x11] s0 s' →
      s'.readReg64 .x10 = BitVec.ofNat 64 (bigBitLen (bigVal f)) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f ∗ R) post) :
    ∀ i (s : State), i < 44 → s.pc = base + 0x2684#64 → Keeps [.x10, .x11] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 i → (∀ j, i < j → j < 44 → f j = 0#64) →
      SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2684
  have hf1 := stage2_fetch base stage2_decode_0x2688
  have hf2 := stage2_fetch base stage2_decode_0x268c
  have hf3 := stage2_fetch base stage2_decode_0x2690
  have hf4 := stage2_fetch base stage2_decode_0x2694
  have hf5 := stage2_fetch base stage2_decode_0x2698
  have hf6 := stage2_fetch base stage2_decode_0x269c
  have hf7 := stage2_fetch base stage2_decode_0x26a0
  have hf8 := stage2_fetch base stage2_decode_0x26a4
  have hf9 := stage2_fetch base stage2_decode_0x26a8
  have hf10 := stage2_fetch base stage2_decode_0x26ac
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro s hi hpc hk hx10 hz
    have hrun : s.status = .Running := hk.1
    have h19 : s.readReg64 .x19 = a := (hk.2.2.1 .x19 (by simp)).trans hx19
    refine step_ldr64_reg_lsl3 (k := 0x2684#64) hpc hrun hf0 h19 hx10
      (bigBuf_load (i := i) hi (by rw [lsl3_eq _ (by omega)])) rfl ?_
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    by_cases hne : f i = 0#64
    · rw [if_neg (by simp [hne])]
      wp_step
      wp_step
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_neg (by rw [one_sle_ofNat (by decide)]; omega)]
        wp_step
        refine big_step_ret (by simp) (by simp [hrun]) hf5 rfl ?_
        refine hnext _ ?_ ?_ ?_
        · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
        · keeps_tac hk
        · regs_simp []
          have hall : ∀ j, j < 44 → f j = 0#64 := fun j hj => by
            by_cases h0 : j = 0
            · subst h0; exact hne
            · exact hz j (by omega) hj
          have hv : bigVal f = 0 := bigValN_eq_zero hall
          simp [bigBitLen, hv]
      · rw [if_pos ((one_sle_ofNat (by omega)).2 (by omega))]
        refine ih (i - 1) (by omega) _ (by omega) ?_ ?_ ?_ ?_
        · rw [State.pc_setPC]
        · keeps_tac hk
        · regs_simp [ofNat_sub_one (show 1 ≤ i by omega)]
        · intro j h1 h2
          by_cases hj : j = i
          · subst hj; exact hne
          · exact hz j (by omega) h2
    · rw [if_pos (by simpa using hne)]
      wp_step
      wp_step
      wp_step
      wp_step
      refine big_step_ret (by simp) (by simp [hrun]) hf10 rfl ?_
      refine hnext _ ?_ ?_ ?_
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
      · regs_simp []
        obtain ⟨hc, hL⟩ := countLeadingZeros_eq (f i) hne
        obtain ⟨hv0, hlog⟩ := bigVal_log2_top hi hz hne
        rw [← ofNat_countLeadingZeros64, hc]
        unfold bigBitLen
        rw [if_neg hv0, hlog]
        generalize Nat.log2 (f i).toNat = L at *
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega

/-- **`.Lbig_bitlen`** (`x19` = the buffer): `x10 = ` the number of bits of `bigVal f` (`0` for
    zero); writes only `x10`, `x11` (and the flags); the buffer is unchanged. -/
theorem big_bitlen_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_bitlen) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a)
    (hnext : ∀ s' : State, s'.pc = s.readReg64 .x30 → Keeps [.x10, .x11] s s' →
      s'.readReg64 .x10 = BitVec.ofNat 64 (bigBitLen (bigVal f)) →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2680
  change s.pc = base + 0x2680#64 at hpc
  have hloop := big_bitlen_loop (target_pc := target_pc) (post := post) base a f R s hx19
    hnext 43
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  exact hloop _ (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    (fun j h1 h2 => by omega)

end SimdJson.Stage2
