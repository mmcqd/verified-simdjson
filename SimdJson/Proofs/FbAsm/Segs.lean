import SimdJson.Proofs.FbAsm.Pure
import SimdJson.Proofs.Fb.NDInit

/-!
# Exact fallback assembly: two segment lemmas restated with what the chain needs

`fa_post_scan` is `fb_post_scan` whose fail and underflow exits also report that the digit
bytes keep their length (needed to rebuild `Data.low`); `fa_nd_init` is `fb_nd_init` that also
reports `x21` unchanged (`fb_chunk_loop` needs `x21 = sp + 1216`). Proofs as in `Fb/Trim.lean`
and `Fb/NDInit.lean`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte fbTrim)
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

/-- **`.Lfb_parsed`** (`0x22e4`) to `0x2334`: zero mantissa, sticky digit, trim, `sci` bounds. -/
theorem fa_post_scan {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (Q : SepProp) (dg : List (BitVec 8)) (s : State)
    (digs : List Nat) (trunc : Bool) (fe : Int)
    (hpc : s.pc = base + 0x22e4#64) (hrun : s.status = .Running)
    (h21 : s.readReg64 .x21 = a + 1216#64) (h22 : s.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h23 : s.readReg64 .x23 = (if trunc then 1#64 else 0#64))
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (hdg : FbDigs dg digs) (hdec : FbDec digs) (hlen : digs.length ≤ 768)
    (hfe1 : -2 ^ 61 < fe) (hfe2 : fe < 2 ^ 61)
    (kz : digs = [] → ∀ t, t.pc = base + 0x259c#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg) ∗ Q) post)
    (kfail : digs ≠ [] →
      309 < (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 →
      ∀ t dg', dg'.length = 784 → t.pc = base + 0x25a8#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post)
    (kz2 : digs ≠ [] →
      (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 < -325 →
      ∀ t dg', dg'.length = 784 → t.pc = base + 0x259c#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post)
    (kgo : digs ≠ [] →
      -325 ≤ (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 →
      (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 ≤ 309 →
      ∀ t dg', t.pc = base + 0x2334#64 → Keeps [.x10, .x11, .x22, .x24] s t →
      t.readReg64 .x21 = a + 1216#64 →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbTrimmed digs trunc fe).1.length →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbTrimmed digs trunc fe).2 →
      FbDigs dg' (fbTrimmed digs trunc fe).1 → FbDec (fbTrimmed digs trunc fe).1 →
      0 < (fbTrimmed digs trunc fe).1.length → (fbTrimmed digs trunc fe).1.length ≤ 769 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x22e4
  have hf1 := stage2_fetch base fb_decode_0x22e8
  have hf2 := stage2_fetch base fb_decode_0x22ec
  have hf3 := stage2_fetch base fb_decode_0x22f0
  have hf4 := stage2_fetch base fb_decode_0x22f4
  have hf5 := stage2_fetch base fb_decode_0x22f8
  have hk0 := Keeps.refl [.x10, .x11, .x22, .x24] s hrun
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  rw [fb_beq0 _ (by omega)]
  by_cases h0 : digs = []
  · rw [if_pos (by simp [h0])]
    exact kz h0 _ (by simp) (by keeps_tac hk0)
  rw [if_neg (by simp [h0])]
  have hpos : 0 < digs.length := List.length_pos_iff.mpr h0
  -- the trim, then the bounds, from the sticky result
  have tail : ∀ (t : State) (dg1 : List (BitVec 8)), t.pc = base + 0x22fc#64 →
      Keeps [.x10, .x11, .x22, .x24] s t → t.readReg64 .x21 = a + 1216#64 →
      t.readReg64 .x22 = BitVec.ofNat 64 (fbSticky digs trunc fe).1.length →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbSticky digs trunc fe).2 →
      FbDigs dg1 (fbSticky digs trunc fe).1 → FbDec (fbSticky digs trunc fe).1 →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg1) ∗ Q) post := by
    intro t dg1 hpct hkt ht21 ht22 ht24 hdg1 hdec1
    have hl1 : 0 < (fbSticky digs trunc fe).1.length ∧ (fbSticky digs trunc fe).1.length ≤ 769 ∧
        -2 ^ 61 - 1 < (fbSticky digs trunc fe).2 ∧ (fbSticky digs trunc fe).2 ≤ fe := by
      unfold fbSticky; split <;> simp <;> omega
    refine fb_trim_loop base a Q dg1 s _ _ _ t (Nat.le_refl _) hl1.1 hl1.2.1 hdg1 hdec1 hpct hkt
      ht21 ht22 ht24 ?_
    intro u hku hpcu hu22 hu24
    have hT := fbTrim_len (fbSticky digs trunc fe).1.length (fbSticky digs trunc fe).1
      (fbSticky digs trunc fe).2
    have hTd := fbTrim_dec (fbSticky digs trunc fe).1.length (fbSticky digs trunc fe).1
      (fbSticky digs trunc fe).2 hdec1
    rw [← fbTrimmed] at hu22 hu24 hT hTd
    have hf6 := stage2_fetch base fb_decode_0x231c
    have hf7 := stage2_fetch base fb_decode_0x2320
    have hf8 := stage2_fetch base fb_decode_0x2324
    have hf9 := stage2_fetch base fb_decode_0x2328
    have hf10 := stage2_fetch base fb_decode_0x232c
    have hf11 := stage2_fetch base fb_decode_0x2330
    have hrunu := hku.1
    generalize hsci : (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 = sci
      at kfail kz2 kgo
    have hx : BitVec.ofInt 64 (fbTrimmed digs trunc fe).2 +
        BitVec.ofNat 64 (fbTrimmed digs trunc fe).1.length - 1#64 = BitVec.ofInt 64 sci := by
      rw [← hsci, ← fb_ofInt_pred, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    have hsb1 : -2 ^ 61 - 2 < sci := by omega
    have hsb2 : sci < 2 ^ 61 + 800 := by omega
    wp_step
    wp_step
    wp_step
    wp_step
    have hkut : Keeps [.x10, .x11, .x22, .x24] s u := hku
    rw [fb_slt_309 sci (by omega) (by omega)]
    by_cases hg : 309 < sci
    · rw [if_pos (by simp [hg])]
      exact kfail h0 hg _ _ hdg1.1 (by simp) (by keeps_tac hkut)
    rw [if_neg (by simp [hg])]
    wp_step
    wp_step
    rw [fb_cmn325, fb_slt_m325 sci (by omega) (by omega)]
    by_cases hl : sci < -325
    · rw [if_pos (by simp [hl])]
      exact kz2 h0 hl _ _ hdg1.1 (by simp) (by keeps_tac hkut)
    rw [if_neg (by simp [hl])]
    exact kgo h0 (by omega) (by omega) _ _ (by simp) (by keeps_tac hkut)
      (by regs_simp []; rw [(hku.2.2.1 .x21 (by simp)), h21]) (by regs_simp [hu22])
      (by regs_simp [hu24]) (fbTrim_digs dg1 _ _ _ hdg1) hTd (hT.2.1 hl1.1) (by omega)
  wp_step
  cases trunc with
  | false =>
    rw [if_pos (by simp)]
    exact tail _ dg (by simp) (by keeps_tac hk0) (by regs_simp [h21]) (by regs_simp [h22]; rfl)
      (by regs_simp [h24]; rfl) hdg hdec
  | true =>
    rw [if_neg (by simp)]
    wp_step
    refine fb_step_strb_reg (by simp) (by simp [hrun]) hf3 (by regs_simp [h21]) (by regs_simp [h22])
      (v := BitVec.ofNat 8 1) (by simp [State.readReg32])
      (fb_store_digit (a := a) (Q := Q) digs.length (BitVec.ofNat 8 1) (by rw [hdg.1]; omega))
      rfl ?_
    intro m
    wp_step
    wp_step
    refine tail _ _ (by simp) (by keeps_tac hk0) (by regs_simp [h21])
      (by regs_simp [h22]; simp [fbSticky, fb_ofNat_succ]) (by regs_simp [h24]; simp [fbSticky, fb_ofInt_pred])
      (by simpa [fbSticky] using fbDigs_push hdg 1 (by omega)) ?_
    intro j hj
    simp only [fbSticky, if_true, List.length_append, List.length_singleton] at hj ⊢
    rw [List.getD_eq_getElem?_getD]
    by_cases hjl : j < digs.length
    · rw [List.getElem?_append_left hjl]
      have := hdec j hjl; rw [List.getD_eq_getElem?_getD] at this; exact this
    · rw [List.getElem?_append_right (by omega)]
      have : j - digs.length = 0 := by omega
      simp [this]

/-- `0x2334`: `N = 0`, `D = 1`, `x25 = 0`, then `.Lfb_chunk`. -/
theorem fa_nd_init {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (N D : Nat → BitVec 64) (R : SepProp) (s : State)
    (hpc : s.pc = base + 0x2334#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t N' D', t.pc = base + 0x2350#64 → Keeps fbBuildWs s t →
      t.readReg64 .x21 = s.readReg64 .x21 →
      t.readReg64 .x25 = 0#64 → bigVal N' = 0 → bigVal D' = 1 →
      SepWP (stage2WordsProgram base) tpc t
        (u64Buf (a + 160#64) 44 N' ∗ (u64Buf (a + 512#64) 44 D' ∗ R)) post) :
    SepWP (stage2WordsProgram base) tpc s
      (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ R)) post := by
  have hf0 := stage2_fetch base fb_decode_0x2334
  have hf1 := stage2_fetch base fb_decode_0x2338
  have hf2 := stage2_fetch base fb_decode_0x233c
  have hf3 := stage2_fetch base fb_decode_0x2340
  have hf4 := stage2_fetch base fb_decode_0x2344
  have hf5 := stage2_fetch base fb_decode_0x2348
  have hf6 := stage2_fetch base fb_decode_0x234c
  have hk0 := Keeps.refl fbBuildWs s hrun
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine step_bl (by simp) (by simp [hrun]) hf1 ?_
  refine big_zero_spec base _ (a + 160#64) N _
    (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun])
    (by regs_simp [hsp]) ?_
  intro t1 N1 hpc1 hk1 _ hN1
  have hpc1' : t1.pc = base + 0x233c#64 := by
    rw [hpc1]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrun1 := hk1.1
  have hsp1 : t1.sp = a := by rw [hk1.2.1]; simp [hsp]
  rw [sepConj_left_comm]
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine step_bl (by simp) (by simp [hrun1]) hf3 ?_
  refine big_zero_spec base _ (a + 512#64) D _
    (by simp only [State.pc_setPC, BitVec.add_assoc, BitVec.reduceAdd]) (by simp [hrun1])
    (by regs_simp [hsp1]) ?_
  intro t2 D1 hpc2 hk2 hz2 _
  have hpc2' : t2.pc = base + 0x2344#64 := by
    rw [hpc2]; regs_simp []; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrun2 := hk2.1
  have hsp2 : t2.sp = a := by rw [hk2.2.1]; simp [hsp1]
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  refine fb_step_str64_sp (v := 1#64) (by simp) (by simp [hrun2]) hf5 (by simp [hsp2]) halign (by regs_simp [])
    (bigBuf_store (i := 0) (by omega) (by simp)) rfl ?_
  intro m
  wp_step
  rw [sepConj_left_comm]
  have h21a : t1.readReg64 .x21 = s.readReg64 .x21 := by
    rw [hk1.2.2.1 .x21 (by simp)]; regs_simp []
  have h21b : t2.readReg64 .x21 = s.readReg64 .x21 := by
    rw [hk2.2.2.1 .x21 (by simp)]; regs_simp [h21a]
  refine k _ N1 _ (by simp) ?_ (by regs_simp [h21b]) (by regs_simp []) hN1 (fb_bigVal_one D1 hz2)
  have e1 : Keeps fbBuildWs s t1 := by
    refine Keeps.trans ?_ (Keeps.mono hk1 (by simp)); keeps_tac hk0
  have e2 : Keeps fbBuildWs s t2 := by
    refine Keeps.trans ?_ (Keeps.mono hk2 (by simp)); keeps_tac e1
  keeps_tac e2

end SimdJson.Stage2
