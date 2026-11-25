import SimdJson.Proofs.Fb.Trim

/-!
# Exact fallback: `N` from the digits, 19 at a time (`.Lfb_chunk`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

/-- The value of a digit list, most significant first (`exactFallback`'s fold). -/
def fbVal (l : List Nat) : Nat := l.foldl (fun acc d => acc * 10 + d) 0

theorem fb_foldl_acc (l : List Nat) (acc : Nat) :
    l.foldl (fun acc d => acc * 10 + d) acc = acc * 10 ^ l.length + fbVal l := by
  induction l generalizing acc with
  | nil => simp [fbVal]
  | cons x l ih =>
    simp only [List.foldl_cons, fbVal]
    rw [ih, ih (0 * 10 + x), List.length_cons, Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ l.length)]

theorem fbVal_append (l m : List Nat) : fbVal (l ++ m) = fbVal l * 10 ^ m.length + fbVal m := by
  unfold fbVal; rw [List.foldl_append]; exact fb_foldl_acc m _

theorem fbVal_snoc (l : List Nat) (d : Nat) : fbVal (l ++ [d]) = fbVal l * 10 + d := by
  rw [fbVal_append]; simp [fbVal]

theorem fbVal_cons (x : Nat) (l : List Nat) : fbVal (x :: l) = x * 10 ^ l.length + fbVal l := by
  simp only [fbVal, List.foldl_cons]; rw [fb_foldl_acc]; simp [fbVal]

theorem fbVal_lt (l : List Nat) (h : ∀ d ∈ l, d < 10) : fbVal l < 10 ^ l.length := by
  induction l with
  | nil => simp [fbVal]
  | cons x l ih =>
    rw [fbVal_cons, List.length_cons, Nat.pow_succ]
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x (by simp)
    have : x * 10 ^ l.length + fbVal l < (x + 1) * 10 ^ l.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le this (by rw [Nat.mul_comm (10 ^ l.length)]; exact Nat.mul_le_mul_right _ (by omega))

theorem fbDec_mem {digs : List Nat} (h : FbDec digs) {d : Nat} (hd : d ∈ digs) : d < 10 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  have := h j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this
  exact this

/-- The digits `[i, i + j)`. -/
def fbSeg (digs : List Nat) (i j : Nat) : List Nat := (digs.drop i).take j

theorem fbSeg_succ (digs : List Nat) (i j : Nat) (h : i + j < digs.length) :
    fbSeg digs i (j + 1) = fbSeg digs i j ++ [digs.getD (i + j) 0] := by
  unfold fbSeg
  rw [List.take_succ, List.getElem?_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem fb_ext8 (d : Nat) (hd : d < 256) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 d) = BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- **The inner chunk loop** (`0x2360`): up to 19 digits from `i` into `x26`. -/
theorem fb_chunk_inner {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8)) (digs : List Nat) (i : Nat)
    (hdg : FbDigs dg digs) (hdec : FbDec digs) (hlen : digs.length ≤ 769) (s0 : State)
    (h21 : s0.readReg64 .x21 = a + 1216#64) (h22 : s0.readReg64 .x22 = BitVec.ofNat 64 digs.length) :
    ∀ (n j : Nat) (s : State), j + n = 19 → i + j ≤ digs.length →
      s.pc = base + 0x2360#64 → Keeps [.x10, .x25, .x26, .x27] s0 s →
      s.readReg64 .x25 = BitVec.ofNat 64 (i + j) → s.readReg64 .x27 = BitVec.ofNat 64 j →
      s.readReg64 .x26 = BitVec.ofNat 64 (fbVal (fbSeg digs i j)) →
      (∀ t, Keeps [.x10, .x25, .x26, .x27] s0 t → t.pc = base + 0x2388#64 →
        t.readReg64 .x25 = BitVec.ofNat 64 (i + min 19 (digs.length - i)) →
        t.readReg64 .x27 = BitVec.ofNat 64 (min 19 (digs.length - i)) →
        t.readReg64 .x26 = BitVec.ofNat 64 (fbVal (fbSeg digs i (min 19 (digs.length - i)))) →
        SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg) ∗ Q) post) →
      SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2360
  have hf1 := stage2_fetch base fb_decode_0x2364
  have hf2 := stage2_fetch base fb_decode_0x2368
  have hf3 := stage2_fetch base fb_decode_0x236c
  have hf4 := stage2_fetch base fb_decode_0x2370
  have hf5 := stage2_fetch base fb_decode_0x2374
  have hf6 := stage2_fetch base fb_decode_0x2378
  have hf7 := stage2_fetch base fb_decode_0x237c
  have hf8 := stage2_fetch base fb_decode_0x2380
  have hf9 := stage2_fetch base fb_decode_0x2384
  intro n
  induction n with
  | zero =>
    intro j s hj hij hpc hk h25 h27 h26 k
    have hrun := hk.1
    have h22s := (hk.2.2.1 .x22 (by simp)).trans h22
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_ofNat _ _ (by omega) (by omega)]
    have hm : min 19 (digs.length - i) = j := by omega
    rw [hm] at k
    by_cases hc : digs.length ≤ i + j
    · rw [if_pos (by simp [hc])]
      exact k _ (by keeps_tac hk) (by simp) (by regs_simp [h25]) (by regs_simp [h27])
        (by regs_simp [h26])
    · rw [if_neg (by simp [hc])]
      wp_step
      wp_step
      rw [fb_ule_ofNat _ _ (by omega) (by omega), if_pos (by simp; omega)]
      exact k _ (by keeps_tac hk) (by simp) (by regs_simp [h25]) (by regs_simp [h27])
        (by regs_simp [h26])
  | succ n ih =>
    intro j s hj hij hpc hk h25 h27 h26 k
    have hrun := hk.1
    have h22s := (hk.2.2.1 .x22 (by simp)).trans h22
    have h21s := (hk.2.2.1 .x21 (by simp)).trans h21
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_ofNat _ _ (by omega) (by omega)]
    by_cases hc : digs.length ≤ i + j
    · rw [if_pos (by simp [hc])]
      have hm : min 19 (digs.length - i) = j := by omega
      rw [hm] at k
      exact k _ (by keeps_tac hk) (by simp) (by regs_simp [h25]) (by regs_simp [h27])
        (by regs_simp [h26])
    rw [if_neg (by simp [hc])]
    wp_step
    wp_step
    rw [fb_ule_ofNat _ _ (by omega) (by omega), if_neg (by simp; omega)]
    refine step_ldrb_reg (by simp) (by simp [hrun]) hf4 (by regs_simp [h21s]) (by regs_simp [h25])
      (fb_load_digit (a := a) (Q := Q) (i + j) (by rw [hdg.1]; omega)) rfl ?_
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    have hd := hdec (i + j) (by omega)
    have hv : fbVal (fbSeg digs i j) < 10 ^ 18 := by
      have := fbVal_lt (fbSeg digs i j) (fun d hd' => fbDec_mem hdec
        (List.mem_of_mem_drop (List.mem_of_mem_take hd')))
      have hl : (fbSeg digs i j).length ≤ 18 := by simp [fbSeg]; omega
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hl)
    rw [hdg.2 (i + j) (by omega), fb_ext8 _ (by omega), fb_mul10 _ _ (by omega)]
    refine ih (j + 1) _ (by omega) (by omega) (by simp) (by keeps_tac hk) ?_ ?_ ?_ k
    · regs_simp [h25]; rw [fb_ofNat_succ, Nat.add_assoc]
    · regs_simp [h27]; rw [fb_ofNat_succ]
    · regs_simp []; rw [fbSeg_succ digs i j (by omega), fbVal_snoc]

theorem fb_pow10_769 : 10 ^ 769 < 2 ^ 2816 := by decide +kernel

theorem fbVal_take_lt (digs : List Nat) (hdec : FbDec digs) (hlen : digs.length ≤ 769) (k : Nat) :
    fbVal (digs.take k) < 2 ^ 2816 := by
  have h1 := fbVal_lt (digs.take k) (fun d hd => fbDec_mem hdec (List.mem_of_mem_take hd))
  have h2 : 10 ^ (digs.take k).length ≤ 10 ^ 769 :=
    Nat.pow_le_pow_right (by omega) (by simp; omega)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_of_lt (Nat.lt_of_le_of_lt h2 fb_pow10_769))

theorem fb_tab_addr (tb : BitVec 64) (k : Nat) (hk : k < 20) :
    tb + 13232#64 + BitVec.ofNat 64 k <<< 3 = tb + BitVec.ofNat 64 (13232 + 8 * k) := by
  rw [lsl3_eq k (by omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem fbSeg_take (digs : List Nat) (i j : Nat) :
    digs.take i ++ fbSeg digs i j = digs.take (i + j) := by
  unfold fbSeg; rw [List.take_add]

/-- The registers the build of `N` and `D` writes. -/
abbrev fbBuildWs : List Reg :=
  [.x10, .x11, .x12, .x14, .x15, .x19, .x20, .x21, .x25, .x26, .x27, .x30]

/-- **The outer chunk loop** (`.Lfb_chunk`, `0x2350`): `N = fbVal digs`. -/
theorem fb_chunk_loop {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a tb : BitVec 64) (Q : SepProp) (dg : List (BitVec 8)) (digs : List Nat)
    (hdg : FbDigs dg digs) (hdec : FbDec digs) (hlen : digs.length ≤ 769) (s0 : State)
    (h22 : s0.readReg64 .x22 = BitVec.ofNat 64 digs.length) (h7 : s0.readReg64 .x7 = tb)
    (hsp : s0.sp = a)
    (htab : ∀ (N : Nat → BitVec 64) (k : Nat), k < 20 →
      SepLoad64 (tb + BitVec.ofNat 64 (13232 + 8 * k))
        (((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N ∗ Q)) (BitVec.ofNat 64 (10 ^ k))) :
    ∀ (n i : Nat) (N : Nat → BitVec 64) (s : State), digs.length - i ≤ n → i ≤ digs.length →
      s.pc = base + 0x2350#64 → Keeps fbBuildWs s0 s →
      s.readReg64 .x21 = a + 1216#64 → s.readReg64 .x25 = BitVec.ofNat 64 i →
      bigVal N = fbVal (digs.take i) →
      (∀ t N', Keeps fbBuildWs s0 t → t.pc = base + 0x23a8#64 → bigVal N' = fbVal digs →
        SepWP (stage2WordsProgram base) tpc t
          (((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N' ∗ Q)) post) →
      SepWP (stage2WordsProgram base) tpc s
        (((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N ∗ Q)) post := by
  have hf0 := stage2_fetch base fb_decode_0x2350
  have hf1 := stage2_fetch base fb_decode_0x2354
  have hf2 := stage2_fetch base fb_decode_0x2358
  have hf3 := stage2_fetch base fb_decode_0x235c
  have hf4 := stage2_fetch base fb_decode_0x2388
  have hf5 := stage2_fetch base fb_decode_0x238c
  have hf6 := stage2_fetch base fb_decode_0x2390
  have hf7 := stage2_fetch base fb_decode_0x2394
  have hf8 := stage2_fetch base fb_decode_0x2398
  have hf9 := stage2_fetch base fb_decode_0x239c
  have hf10 := stage2_fetch base fb_decode_0x23a0
  have hf11 := stage2_fetch base fb_decode_0x23a4
  intro n
  induction n with
  | zero =>
    intro i N s hn hi hpc hk h21 h25 hN k
    have hrun := hk.1
    have h22s := (hk.2.2.1 .x22 (by simp)).trans h22
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_ofNat _ _ (by omega) (by omega), if_pos (by simp; omega)]
    have hi' : i = digs.length := by omega
    subst hi'
    exact k _ N (by keeps_tac hk) (by simp) (by rw [hN, List.take_length])
  | succ n ih =>
    intro i N s hn hi hpc hk h21 h25 hN k
    have hrun := hk.1
    have h22s := (hk.2.2.1 .x22 (by simp)).trans h22
    have h7s := (hk.2.2.1 .x7 (by simp)).trans h7
    have hsps : s.sp = a := hk.2.1.trans hsp
    show SepWP (stage2WordsProgram base) _ _ _ _
    wp_step
    wp_step
    rw [fb_ule_ofNat _ _ (by omega) (by omega)]
    by_cases hend : digs.length ≤ i
    · rw [if_pos (by simp; omega)]
      have hi' : i = digs.length := by omega
      subst hi'
      exact k _ N (by keeps_tac hk) (by simp) (by rw [hN, List.take_length])
    rw [if_neg (by simp; omega)]
    wp_step
    wp_step
    refine fb_chunk_inner base a (u64Buf (a + 160#64) 44 N ∗ Q) dg digs i hdg hdec hlen s h21
      h22s 19 0 _ rfl (by omega) (by simp) (by keeps_tac (Keeps.refl _ s hrun))
      (by regs_simp [h25]; rfl) (by regs_simp []) (by regs_simp []; rfl) ?_
    intro t1 hk1 hpc1 h25t h27t h26t
    generalize hjj : min 19 (digs.length - i) = jj at h25t h27t h26t
    have hjj1 : 1 ≤ jj := by omega
    have hjj19 : jj ≤ 19 := by omega
    have hrun1 := hk1.1
    have hsp1 : t1.sp = a := hk1.2.1.trans hsps
    have h7t : t1.readReg64 .x7 = tb := (hk1.2.2.1 .x7 (by simp)).trans h7s
    wp_step
    wp_step
    wp_step
    refine step_ldr64_reg_lsl3 (a := tb + 13232#64) (b := BitVec.ofNat 64 jj) (by simp)
      (by simp [hrun1]) hf7 (by regs_simp [h7t]) (by regs_simp [h27t])
      (by rw [fb_tab_addr tb jj (by omega)]; exact htab N jj (by omega)) rfl ?_
    wp_step
    rw [sepConj_left_comm]
    refine step_bl (by simp) (by simp [hrun1]) hf9 ?_
    refine big_mul_add_spec base _ (a + 160#64) N _ (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd])
      (by simp [hrun1]) (by regs_simp [hsp1]) ?_
    intro t2 N2 hpc2 hk2 _ hex
    have hv := fbVal_take_lt digs hdec hlen (i + jj)
    rw [← fbSeg_take, fbVal_append] at hv
    have hsegl : (fbSeg digs i jj).length = jj := by simp [fbSeg]; omega
    rw [hsegl] at hv
    have hp19 : 10 ^ jj < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hjj19) (by decide)
    have hsv : fbVal (fbSeg digs i jj) < 2 ^ 64 := by
      have := fbVal_lt (fbSeg digs i jj) (fun d hd' => fbDec_mem hdec
        (List.mem_of_mem_drop (List.mem_of_mem_take hd')))
      rw [hsegl] at this; omega
    have hN2 : bigVal N2 = fbVal (digs.take (i + jj)) := by
      rw [← fbSeg_take, fbVal_append, hsegl, ← hN]
      refine (hex ?_).trans ?_
      · regs_simp [h26t]; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp19,
          Nat.mod_eq_of_lt hsv, hN]; exact hv
      · regs_simp [h26t]; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp19,
          Nat.mod_eq_of_lt hsv]
    rw [sepConj_left_comm]
    have hrun2 := hk2.1
    have hpc2' : t2.pc = base + 0x23a0#64 := by
      rw [hpc2]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    clear hpc2
    wp_step
    wp_step
    refine ih (i + jj) N2 _ (by omega) (by omega) (by simp) ?_ ?_ ?_ hN2 k
    · refine Keeps.setPC (Keeps.write ?_ (by simp) (by simp))
      refine Keeps.trans ?_ (Keeps.mono hk2 (by simp))
      keeps_tac (Keeps.trans hk (Keeps.mono hk1 (by simp)))
    · regs_simp []; rw [hk2.2.1]; simp [hsp1]
    · regs_simp []; rw [hk2.2.2.1 .x25 (by simp)]; regs_simp [h25t]

end SimdJson.Stage2
