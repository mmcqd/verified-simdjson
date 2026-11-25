import SimdJson.Proofs.Big.Defs

/-!
# `.Lbig_zero` and `.Lbig_copy`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set u64Buf_congr)

set_option linter.literalFetch false

/-- `f` with its words below `n` cleared. -/
def zeroBelow (f : Nat → BitVec 64) (n : Nat) : Nat → BitVec 64 :=
  fun i => if i < n then 0#64 else f i

theorem big_zero_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hnext : ∀ s' : State, s'.pc = s0.readReg64 .x30 → Keeps [.x10, .x11] s0 s' →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 (zeroBelow f 44) ∗ R) post) :
    ∀ n j (s : State), j + n = 22 → 0 < n → s.pc = base + 0x25d4#64 →
      Keeps [.x10, .x11] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 n → s.readReg64 .x11 = a + BitVec.ofNat 64 (16 * j) →
      SepWP (machineCode base) target_pc s (u64Buf a 44 (zeroBelow f (2 * j)) ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x25d4
  have hf1 := stage2_fetch base stage2_decode_0x25d8
  have hf2 := stage2_fetch base stage2_decode_0x25dc
  have hf3 := stage2_fetch base stage2_decode_0x25e0
  intro n
  induction n with
  | zero => intro j s _ h; omega
  | succ n ih =>
    intro j s hjn _ hpc hk hx10 hx11
    refine step_stp64_post (k := 0x25d4#64) (v1 := 0#64) (v2 := 0#64) hpc hk.1 hf0 hx11 (by simp) (by simp)
      (bigBuf_store (i := 2 * j) (by omega) ?_) (bigBuf_store (i := 2 * j + 1) (by omega) ?_) rfl ?_
    · rw [show 8 * (2 * j) = 16 * j by omega]
    · rw [show 16 * j = 8 * (2 * j) by omega, addr_step]
    intro m
    have hrun : s.status = .Running := hk.1
    have hmem : u64Set (u64Set (zeroBelow f (2 * j)) (2 * j) 0#64) (2 * j + 1) 0#64 =
        zeroBelow f (2 * (j + 1)) := by
      funext i; simp only [u64Set, zeroBelow]
      by_cases h1 : i = 2 * j + 1
      · rw [if_pos h1, if_pos (by omega)]
      · by_cases h2 : i = 2 * j
        · rw [if_neg h1, if_pos h2, if_pos (by omega)]
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : i < 2 * j
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega)]
    rw [hmem]
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by decide)]
      refine big_step_ret (by simp) (by simp [hrun]) hf3 rfl ?_
      have hj : j = 21 := by omega
      subst hj
      refine hnext _ ?_ ?_
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
    · rw [if_pos ((ofNat_succ_ne_one (by omega)).2 hn)]
      refine ih (j + 1) _ (by omega) (by omega) ?_ ?_ ?_ ?_
      · rw [State.pc_setMem, State.pc_setPC]
      · keeps_tac hk
      · regs_simp [ofNat_succ_sub_one]
      · regs_simp [addr_step a 16 j]

/-- **`.Lbig_zero`** (`x19` = the buffer): clears all 44 words, writing only `x10`, `x11` (and
    the flags). A caller at a `bl .Lbig_zero` applies `step_bl` and then this lemma with
    `s := ` the state after the `bl` (so `s.readReg64 .x30` is the return address). -/
theorem big_zero_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_zero) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11] s s' → (∀ i, i < 44 → f' i = 0#64) → bigVal f' = 0 →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x25cc
  have hf1 := stage2_fetch base stage2_decode_0x25d0
  change s.pc = base + 0x25cc#64 at hpc
  have hz : ∀ i, i < 44 → zeroBelow f 44 i = 0#64 := fun i hi => by simp [zeroBelow, hi]
  have hloop := big_zero_loop (target_pc := target_pc) (post := post) base a f R s
    (fun s' h1 h2 => hnext s' _ h1 h2 hz (bigValN_eq_zero hz))
  have hloop0 := hloop 22 0
  have h0 : zeroBelow f (2 * 0) = f := by funext i; simp [zeroBelow]
  rw [h0] at hloop0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  refine hloop0 _ rfl (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    (by regs_simp [hx19]; simp)

/-- `f` with its words below `n` replaced by those of `g`. -/
def copyBelow (f g : Nat → BitVec 64) (n : Nat) : Nat → BitVec 64 :=
  fun i => if i < n then g i else f i

theorem big_copy_loop {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp) (s0 : State)
    (hnext : ∀ s' : State, s'.pc = s0.readReg64 .x30 → Keeps [.x10, .x11, .x12, .x14, .x15] s0 s' →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 (copyBelow f g 44) ∗ u64Buf b 44 g ∗ R)
        post) :
    ∀ n j (s : State), j + n = 22 → 0 < n → s.pc = base + 0x25f0#64 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s0 s →
      s.readReg64 .x10 = BitVec.ofNat 64 n → s.readReg64 .x14 = a + BitVec.ofNat 64 (16 * j) →
      s.readReg64 .x15 = b + BitVec.ofNat 64 (16 * j) →
      SepWP (machineCode base) target_pc s
        (u64Buf a 44 (copyBelow f g (2 * j)) ∗ u64Buf b 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x25f0
  have hf1 := stage2_fetch base stage2_decode_0x25f4
  have hf2 := stage2_fetch base stage2_decode_0x25f8
  have hf3 := stage2_fetch base stage2_decode_0x25fc
  have hf4 := stage2_fetch base stage2_decode_0x2600
  intro n
  induction n with
  | zero => intro j s _ h; omega
  | succ n ih =>
    intro j s hjn _ hpc hk hx10 hx14 hx15
    have hrun : s.status = .Running := hk.1
    refine step_ldp64_post (k := 0x25f0#64) hpc hrun hf0 hx15
      (bigBuf_load2 (i := 2 * j) (by omega) ?_) (bigBuf_load2 (i := 2 * j + 1) (by omega) ?_) rfl ?_
    · rw [show 8 * (2 * j) = 16 * j by omega]
    · rw [show 16 * j = 8 * (2 * j) by omega, addr_step]
    refine step_stp64_post (k := 0x25f4#64) (a := a + BitVec.ofNat 64 (16 * j)) (v1 := g (2 * j)) (v2 := g (2 * j + 1)) (by simp)
      (by simp [hrun]) hf1 (by regs_simp [hx14]) (by regs_simp []) (by regs_simp [])
      (bigBuf_store (i := 2 * j) (by omega) ?_) (bigBuf_store (i := 2 * j + 1) (by omega) ?_) rfl ?_
    · rw [show 8 * (2 * j) = 16 * j by omega]
    · rw [show 16 * j = 8 * (2 * j) by omega, addr_step]
    intro m
    have hmem : u64Set (u64Set (copyBelow f g (2 * j)) (2 * j) (g (2 * j))) (2 * j + 1)
        (g (2 * j + 1)) = copyBelow f g (2 * (j + 1)) := by
      funext i; simp only [u64Set, copyBelow]
      by_cases h1 : i = 2 * j + 1
      · rw [if_pos h1, if_pos (by omega), h1]
      · by_cases h2 : i = 2 * j
        · rw [if_neg h1, if_pos h2, if_pos (by omega), h2]
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : i < 2 * j
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega)]
    rw [hmem]
    show SepWP (stage2WordsProgram base) _ _ _ _
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by decide)]
      refine big_step_ret (by simp) (by simp [hrun]) hf4 rfl ?_
      have hj : j = 21 := by omega
      subst hj
      refine hnext _ ?_ ?_
      · rw [State.pc_setPC]; regs_simp []; exact hk.2.2.1 (.gpr 30#5) (by simp)
      · keeps_tac hk
    · rw [if_pos ((ofNat_succ_ne_one (by omega)).2 hn)]
      refine ih (j + 1) _ (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
      · rw [State.pc_setMem, State.pc_setPC]
      · keeps_tac hk
      · regs_simp [ofNat_succ_sub_one]
      · regs_simp [hx14, addr_step a 16 j]
      · regs_simp [hx15, addr_step b 16 j]

/-- **`.Lbig_copy`** (`x19` = destination, `x20` = source, two distinct buffers): copies the 44
    words, writing only `x10`, `x11`, `x12`, `x14`, `x15` (and the flags). -/
theorem big_copy_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a b : BitVec 64) (f g : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base + Stage2Labels.big_copy) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = a) (hx20 : s.readReg64 .x20 = b)
    (hnext : ∀ (s' : State) (f' : Nat → BitVec 64), s'.pc = s.readReg64 .x30 →
      Keeps [.x10, .x11, .x12, .x14, .x15] s s' → (∀ i, i < 44 → f' i = g i) →
      bigVal f' = bigVal g →
      SepWP (machineCode base) target_pc s' (u64Buf a 44 f' ∗ u64Buf b 44 g ∗ R) post) :
    SepWP (machineCode base) target_pc s (u64Buf a 44 f ∗ u64Buf b 44 g ∗ R) post := by
  have hf0 := stage2_fetch base stage2_decode_0x25e4
  have hf1 := stage2_fetch base stage2_decode_0x25e8
  have hf2 := stage2_fetch base stage2_decode_0x25ec
  change s.pc = base + 0x25e4#64 at hpc
  have hz : ∀ i, i < 44 → copyBelow f g 44 i = g i := fun i hi => by simp [copyBelow, hi]
  have hloop := big_copy_loop (target_pc := target_pc) (post := post) base a b f g R s
    (fun s' h1 h2 => hnext s' _ h1 h2 hz (bigValN_congr hz))
  have hloop0 := hloop 22 0
  have h0 : copyBelow f g (2 * 0) = f := by funext i; simp [copyBelow]
  rw [h0] at hloop0
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  refine hloop0 _ rfl (by decide) (by simp) (by keeps_tac (Keeps.refl _ s hrun)) (by regs_simp [])
    (by regs_simp [hx19]; simp) (by regs_simp [hx20]; simp)

end SimdJson.Stage2
