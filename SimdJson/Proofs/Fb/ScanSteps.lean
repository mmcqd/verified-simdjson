import SimdJson.Proofs.Fb.ExpLoop

/-!
# Exact fallback: the straight-line pieces of the scan
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte)

set_option linter.literalFetch false

/-- Slot `0` (`neg`) replaced. -/
def fbSc0 (sc : Nat → BitVec 64) (v : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = 0 then v else sc i

theorem fb_bne_byte (b : UInt8) (c : Nat) (hc : c < 256) :
    (BitVec.zeroExtend 32 b.toBitVec != BitVec.ofNat 32 c) = !(b == UInt8.ofNat c) := by
  have hb := b.toNat_lt
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.toNat_eq,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  have e : b = UInt8.ofNat c ↔ b.toNat = c := by
    constructor
    · intro h; subst h; simp; omega
    · intro h; subst h; simp
  rw [e]; omega

theorem fb_slot0 (a : BitVec 64) (sc : Nat → BitVec 64) (v : BitVec 64) :
    fbSlotCells a (fbSc0 sc v) = (((a + 112#64) ↦₆₄ v) ∗ ((a + 120#64) ↦₆₄ sc 1) ∗
      ((a + 128#64) ↦₆₄ sc 2) ∗ ((a + 136#64) ↦₆₄ sc 3)) := rfl

/-- `0x2194`: the sign, then `x21 = sp + 1216`, `x22 = x23 = x24 = 0`. -/
theorem fb_scan_init {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a bf : BitVec 64) (inp : Input) (p : Nat)
    (sc : Nat → BitVec 64) (D Q : SepProp)
    (hpc : s.pc = base + 0x2194#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h0 : s.readReg64 .x0 = bf) (h9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hld : SepLoad8 (bf + BitVec.ofNat 64 p) (D ∗ fbSlotCells a sc ∗ Q) (byte inp p).toBitVec)
    (k : ∀ t, t.pc = base + 0x21c4#64 → Keeps fbScanWs s t →
      t.readReg64 .x19 = bf + BitVec.ofNat 64 (if byte inp p == 0x2d then p + 1 else p) →
      t.readReg64 .x21 = a + 1216#64 → t.readReg64 .x22 = 0#64 → t.readReg64 .x23 = 0#64 →
      t.readReg64 .x24 = 0#64 →
      SepWP (stage2WordsProgram base) tpc t
        (D ∗ fbSlotCells a (fbSc0 sc (if byte inp p == 0x2d then 1#64 else 0#64)) ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (D ∗ fbSlotCells a sc ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2194
  have hf1 := stage2_fetch base fb_decode_0x2198
  have hf2 := stage2_fetch base fb_decode_0x219c
  have hf3 := stage2_fetch base fb_decode_0x21a0
  have hf4 := stage2_fetch base fb_decode_0x21a4
  have hf5 := stage2_fetch base fb_decode_0x21a8
  have hf6 := stage2_fetch base fb_decode_0x21ac
  have hf7 := stage2_fetch base fb_decode_0x21b0
  have hf8 := stage2_fetch base fb_decode_0x21b4
  have hf9 := stage2_fetch base fb_decode_0x21b8
  have hf10 := stage2_fetch base fb_decode_0x21bc
  have hf11 := stage2_fetch base fb_decode_0x21c0
  show SepWP (stage2WordsProgram base) _ _ _ _
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step
  wp_step
  refine fb_step_ldrb0 (by simp) (by simp [hrun]) hf2 (by regs_simp [h0, h9]) hld rfl ?_
  wp_step
  wp_step
  rw [show (45#32 : BitVec 32) = BitVec.ofNat 32 45 from rfl, fb_bne_byte _ 45 (by omega)]
  have hk0 := Keeps.refl fbScanWs s hrun
  unfold fbSlotCells
  by_cases hb : byte inp p = 45
  · rw [if_neg (by simp [hb])]
    simp only [fb_slot0, show (byte inp p == 0x2d) = true from by simp [hb], ite_true] at k
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    refine k _ (by simp) (by keeps_tac hk0) (by regs_simp [h0, h9]; rw [BitVec.add_assoc, fb_ofNat_succ]) (by regs_simp [hsp])
      (by regs_simp []) (by regs_simp []) (by regs_simp [])
  · rw [if_pos (by simp [hb])]
    simp only [fb_slot0, show (byte inp p == 0x2d) = false from by simp [hb], Bool.false_eq_true,
      ite_false] at k
    wp_step; wp_step; wp_step; wp_step; wp_step
    refine k _ (by simp) (by keeps_tac hk0) (by regs_simp [h0, h9]) (by regs_simp [hsp])
      (by regs_simp []) (by regs_simp []) (by regs_simp [])

theorem fb_u8_beq (b c : UInt8) : (b == c) = (b.toBitVec == c.toBitVec) := by
  rw [Bool.eq_iff_iff]; simp [UInt8.toBitVec_inj]

theorem fb_exp_bv (x : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 x ||| 137438953504#64) != 101#32) =
      !(x == 0x65#8 || x == 0x45#8) := by
  bv_decide

theorem fb_sign_bv (x : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 x - 43#32) &&&
      18446744065119617021#64) == 0#32) = (x == 0x2b#8 || x == 0x2d#8) := by
  bv_decide

theorem fb_isExp (b : UInt8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b.toBitVec ||| 137438953504#64) != 101#32) =
      !SimdJson.Model.Stage2.isExpChar b := by
  rw [fb_exp_bv]; simp only [SimdJson.Model.Stage2.isExpChar, fb_u8_beq]; rfl

theorem fb_isSign (b : UInt8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec - 43#32) &&&
      18446744065119617021#64) == 0#32) =
      SimdJson.Model.Stage2.isSignChar b := by
  rw [fb_sign_bv]; simp only [SimdJson.Model.Stage2.isSignChar, fb_u8_beq]; rfl

/-- `0x220c`: `cmp w10, #'.'; b.ne 0x2270; add x19, x19, #1`. -/
theorem fb_dot {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (b : UInt8) (x : BitVec 64)
    (hpc : s.pc = base + 0x220c#64) (hrun : s.status = .Running)
    (h10 : s.readReg64 .x10 = BitVec.zeroExtend 64 b.toBitVec) (h19 : s.readReg64 .x19 = x)
    (kdot : ∀ t, b = 0x2e → t.pc = base + 0x2218#64 → Keeps [.x19] s t →
      t.readReg64 .x19 = x + 1#64 → SepWP (stage2WordsProgram base) tpc t P post)
    (kno : ∀ t, b ≠ 0x2e → t.pc = base + 0x2270#64 → Keeps [] s t →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base fb_decode_0x220c
  have hf1 := stage2_fetch base fb_decode_0x2210
  have hf2 := stage2_fetch base fb_decode_0x2214
  show SepWP (stage2WordsProgram base) _ _ _ _
  have hk0 := Keeps.refl [] s hrun
  have hk1 := Keeps.refl [.x19] s hrun
  wp_step
  wp_step
  rw [show (46#32 : BitVec 32) = BitVec.ofNat 32 46 from rfl, fb_bne_byte _ 46 (by omega)]
  by_cases hb : b = 46
  · rw [if_neg (by simp [hb])]
    wp_step
    exact kdot _ hb (by simp) (by keeps_tac hk1) (by regs_simp [h19])
  · rw [if_pos (by simp [hb])]
    exact kno _ hb (by simp) (by keeps_tac hk0)

open SimdJson.Model.Stage2 (isExpChar isSignChar expDigits) in
/-- The exponent the scan ends with, from the non-digit byte at `j` after the mantissa. -/
def fbExpFe (inp : Input) (j : Nat) (fe : Int) : Int :=
  if !isExpChar (byte inp j) then fe
  else if inp.bytes.size ≤ j + 1 then fe
  else
    let b1 := byte inp (j + 1)
    let es := if isSignChar b1 then j + 2 else j + 1
    let a := (expDigits inp (inp.bytes.size - es) es 0).2
    if b1 == 0x2d then fe - a else fe + a

/-- `0x22d8`: `x24 += (x25 ? -x26 : x26)`. -/
theorem fb_exp_apply {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (neg : Bool) (fe : Int) (acc : Nat)
    (hacc : acc < 2 ^ 62)
    (hpc : s.pc = base + 0x22d8#64) (hrun : s.status = .Running)
    (h25 : s.readReg64 .x25 = (if neg then 1#64 else 0#64))
    (h26 : s.readReg64 .x26 = BitVec.ofNat 64 acc) (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (k : ∀ t, t.pc = base + 0x22e4#64 → Keeps [.x24, .x26] s t →
      t.readReg64 .x24 = BitVec.ofInt 64 (if neg then fe - acc else fe + acc) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base fb_decode_0x22d8
  have hf1 := stage2_fetch base fb_decode_0x22dc
  have hf2 := stage2_fetch base fb_decode_0x22e0
  show SepWP (stage2WordsProgram base) _ _ _ _
  have hk0 := Keeps.refl [.x24, .x26] s hrun
  wp_step
  wp_step
  wp_step
  refine k _ (by simp) (by keeps_tac hk0) ?_
  regs_simp []
  cases neg <;> simp [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast]

open SimdJson.Model.Stage2 (isExpChar isSignChar expDigits) in
/-- **`0x2270`**: an optional exponent after the mantissa (non-digit byte at `j`); leaves at
    `.Lfb_parsed` with `x24 = fbExpFe`. -/
theorem fb_exp_part {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base bf tb : BitVec 64) (inp : Input) (P Q : SepProp) (s0 s : State) (L : Nat)
    (hL1 : L ≤ 10 ^ 15) (hL2 : ∀ x, x < L ↔ x < 10 ^ 15)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64)
    (h1 : s0.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q (byte inp i).toBitVec)
    (htab : SepLoad64 (tb + 13352#64) (P ∗ Q) (BitVec.ofNat 64 L))
    (j : Nat) (fe : Int) (hj : j < inp.bytes.size)
    (hpc : s.pc = base + 0x2270#64) (hk : Keeps fbScanWs s0 s)
    (h10 : s.readReg64 .x10 = BitVec.zeroExtend 64 (byte inp j).toBitVec)
    (h19 : s.readReg64 .x19 = bf + BitVec.ofNat 64 j) (h7 : s.readReg64 .x7 = tb)
    (h24 : s.readReg64 .x24 = BitVec.ofInt 64 fe)
    (k : ∀ t, Keeps fbScanWs s0 t → t.pc = base + 0x22e4#64 →
      t.readReg64 .x24 = BitVec.ofInt 64 (fbExpFe inp j fe) →
      (∀ r : Reg, r ∉ [Reg.x10, .x11, .x19, .x24, .x25, .x26, .x27] →
        t.readReg64 r = s.readReg64 r) →
      SepWP (stage2WordsProgram base) tpc t (P ∗ Q) post) :
    SepWP (stage2WordsProgram base) tpc s (P ∗ Q) post := by
  have hf0 := stage2_fetch base fb_decode_0x2270
  have hf1 := stage2_fetch base fb_decode_0x2274
  have hf2 := stage2_fetch base fb_decode_0x2278
  have hf3 := stage2_fetch base fb_decode_0x227c
  have hf4 := stage2_fetch base fb_decode_0x2280
  have hf5 := stage2_fetch base fb_decode_0x2284
  have hf6 := stage2_fetch base fb_decode_0x2288
  have hf7 := stage2_fetch base fb_decode_0x228c
  have hf8 := stage2_fetch base fb_decode_0x2290
  have hf9 := stage2_fetch base fb_decode_0x2294
  have hf10 := stage2_fetch base fb_decode_0x2298
  have hf11 := stage2_fetch base fb_decode_0x229c
  have hf12 := stage2_fetch base fb_decode_0x22a0
  have hf13 := stage2_fetch base fb_decode_0x22a4
  have hrun := hk.1
  have h1s : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size :=
    (hk.2.2.1 .x1 (by simp [fbScanWs])).trans h1
  have hk0 := Keeps.refl fbScanWs s hrun
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  wp_step
  wp_step
  rw [fb_isExp]
  by_cases he : isExpChar (byte inp j) = true
  · rw [if_neg (by simp [he])]
    wp_step
    wp_step
    wp_step
    rw [BitVec.add_assoc, fb_ofNat_succ, fb_ule_addr bf _ _ (by omega) (by omega)]
    by_cases hend : inp.bytes.size ≤ j + 1
    · rw [if_pos (by simp; omega)]
      refine k _ (by keeps_tac hk) (by simp) (by regs_simp [h24]; simp [fbExpFe, he, hend]) ?_
      intro r hr; regs_simp []
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [hr.1, hr.2.1, hr.2.2.1]
    · rw [if_neg (by simp; omega)]
      refine fb_step_ldrb0 (by simp) (by simp [hrun]) hf6 (by regs_simp [])
        (SepLoad8.right (hld (j + 1) (by omega))) rfl ?_
      wp_step
      wp_step
      wp_step
      wp_step
      wp_step
      wp_step
      rw [fb_isSign, show (45#32 : BitVec 32) = BitVec.ofNat 32 45 from rfl,
        fb_bne_byte _ 45 (by omega)]
      have hes : (if ¬isSignChar (byte inp (j + 1)) = true then bf + BitVec.ofNat 64 (j + 1)
          else bf + BitVec.ofNat 64 (j + 1) + 1#64) =
          bf + BitVec.ofNat 64 (if isSignChar (byte inp (j + 1)) then j + 2 else j + 1) := by
        split <;> rename_i h <;> simp at h <;> simp [h, BitVec.add_assoc, fb_ofNat_succ]
      have h25 : (if (!(byte inp (j + 1) == UInt8.ofNat 45)) = true then 0#64 else 1#64) =
          (if (byte inp (j + 1) == 0x2d) then 1#64 else 0#64) := by
        cases h : (byte inp (j + 1) == 0x2d) <;> simp_all <;> rfl
      rw [hes, h25]
      refine big_step_ldr64_off (k := 0x22a4#64) (by simp) (by simp [hrun]) hf13 (by regs_simp [h7])
        htab rfl ?_
      generalize hesd : (if isSignChar (byte inp (j + 1)) then j + 2 else j + 1) = es at *
      have hes_le : es ≤ inp.bytes.size := by
        have : 0 < 1 := Nat.one_pos
        split at hesd <;> omega
      refine fb_exp_loop base bf inp P Q s0 L hL1 hL2 hnw h1 hld (inp.bytes.size - es) es 0 _
        (by omega) (by decide) (by simp) (by keeps_tac hk) (by regs_simp []) (by regs_simp [])
        (by regs_simp []) ?_
      intro t1 hk1 hpc1 h19t h26t hregs1
      have hacc := expDigits_lt inp (inp.bytes.size - es) es 0 (by decide)
      refine fb_exp_apply base t1 (P ∗ Q) (byte inp (j + 1) == 0x2d) fe _ (by omega) hpc1 hk1.1
        ?_ h26t ?_ ?_
      · rw [hregs1 .x25 (by simp)]; regs_simp []
      · rw [hregs1 .x24 (by simp)]; regs_simp [h24]
      intro t2 hpc2 hk2 h24t
      refine k t2 (Keeps.trans hk1 (Keeps.mono hk2 (by simp))) hpc2 ?_ ?_
      · rw [h24t]
        simp only [fbExpFe, he, hend, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [hesd]
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [hk2.2.2.1 r (by simp [hr.2.2.2.1, hr.2.2.2.2.2.1]), hregs1 r (by simp [hr.1, hr.2.1,
          hr.2.2.1, hr.2.2.2.2.2.1])]
        regs_simp []
        simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]
  · rw [if_pos (by simp [he])]
    refine k _ (by keeps_tac hk) (by simp) (by regs_simp [h24]; simp [fbExpFe, he]) ?_
    intro r hr; regs_simp []
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [hr.1, hr.2.1]

end SimdJson.Stage2
