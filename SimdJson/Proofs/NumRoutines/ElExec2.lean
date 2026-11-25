import SimdJson.Proofs.NumRoutines.ElExec

/-!
# `.Leisel_lemire_fast` from `.Lel_have_prod` on: rounding, ties, subnormals, packing
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem if_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a :=
  if_pos h
theorem if_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b :=
  if_neg h

/-- `bic x14, x14, #(1 << 52); bfi x14, x12, #52, #11`. -/
def elPackBV (m e : BitVec 64) : BitVec 64 :=
  m &&& 18442240474082181119#64 &&& 9227875636482146303#64 ||| (e &&& 2047#64) <<< 52

/-- `.Lel_round` … `.Lel_pack` (sign aside): `none` is the overflow to infinity (`b.gt .Lfail`). -/
def elRound (m54 e : BitVec 64) : Option (BitVec 64) :=
  let m := (m54 + (m54 &&& 1#64)) >>> 1
  if m.getLsbD 53 = true then
    if (2046#64).slt (e + 1#64) = true then none else some (elPackBV 4503599627370496#64 (e + 1#64))
  else if (2046#64).slt e = true then none else some (elPackBV m e)

/-- **`.Lel_round`** to the store (`0x1de4`–`0x1e08`, `.Lel_mant_ovf`). -/
theorem el_round {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (m54 e sb : BitVec 64)
    (hpc : s.pc = base + 0x1de4#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = m54) (h12 : s.readReg64 .x12 = e)
    (hv1 : s.readVReg128 1#5 = sb.zeroExtend 128)
    (kfail : ∀ t, elRound m54 e = none → t.pc = base + 0x19d4#64 → ElKeeps s t →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kst : ∀ t w, elRound m54 e = some w → t.pc = base + 0x1e0c#64 → ElKeeps s t →
      t.readReg64 .x14 = w ||| sb → SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1de4
  have hf1 := stage2_fetch base numr_decode_0x1de8
  have hf2 := stage2_fetch base numr_decode_0x1dec
  have hf3 := stage2_fetch base numr_decode_0x1df0
  have hf4 := stage2_fetch base numr_decode_0x1df4
  have hf5 := stage2_fetch base numr_decode_0x1df8
  have hf6 := stage2_fetch base numr_decode_0x1dfc
  have hf7 := stage2_fetch base numr_decode_0x1e00
  have hf8 := stage2_fetch base numr_decode_0x1e04
  have hf9 := stage2_fetch base numr_decode_0x1e08
  have hg0 := stage2_fetch base numr_decode_0x1ea4
  have hg1 := stage2_fetch base numr_decode_0x1ea8
  have hg2 := stage2_fetch base numr_decode_0x1eac
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step; wp_step
  cases hb : ((m54 + (m54 &&& 1#64)) >>> 1).getLsbD 53
  · rw [if_neg (by simp)]
    cases hg : (2046#64).slt e
    · have hr : elRound m54 e = some (elPackBV ((m54 + (m54 &&& 1#64)) >>> 1) e) := by
        simp only [elRound, hb, hg, Bool.false_eq_true, if_true, if_false]
      wp_step; wp_step; wp_step; wp_step
      refine step_fmovXD_at (k := 0x1e04#64) (a := BitVec.zeroExtend 128 sb) (by simp)
        (by simp [hrun]) hf8 rfl (by simp [hv1]) rfl ?_
      wp_step
      exact kst _ _ hr (by simp) (by el_keeps) (by el_regs [SimdJson.Proofs.NeonSteps.lane64_zero, BitVec.truncate_64_zeroExtend_128]; simp [elPackBV])
    · have hr : elRound m54 e = none := by simp only [elRound, hb, hg, Bool.false_eq_true, if_true, if_false]
      wp_step; wp_step
      exact kfail _ hr (by simp) (by el_keeps)
  · rw [if_pos (by simp)]
    wp_step; wp_step; wp_step
    cases hg : (2046#64).slt (e + 1#64)
    · have hr : elRound m54 e = some (elPackBV 4503599627370496#64 (e + 1#64)) := by
        simp only [elRound, hb, hg, Bool.false_eq_true, if_true, if_false]
      wp_step; wp_step; wp_step; wp_step
      refine step_fmovXD_at (k := 0x1e04#64) (a := BitVec.zeroExtend 128 sb) (by simp)
        (by simp [hrun]) hf8 rfl (by simp [hv1]) rfl ?_
      wp_step
      exact kst _ _ hr (by simp) (by el_keeps) (by el_regs [SimdJson.Proofs.NeonSteps.lane64_zero, BitVec.truncate_64_zeroExtend_128]; simp [elPackBV])
    · have hr : elRound m54 e = none := by simp only [elRound, hb, hg, Bool.false_eq_true, if_true, if_false]
      wp_step; wp_step
      exact kfail _ hr (by simp) (by el_keeps)

/-- `.Lel_check_tie`: `none` is the exact fallback (`q < 0`), `some m` the 54-bit mantissa
    `.Lel_round` continues with (round-half-even adjustment at an exact midpoint). -/
def elTie (m54 hi lo q : BitVec 64) : Option (BitVec 64) :=
  if m54.getLsbD 0 = false then some m54
  else if (m54 <<< ((hi >>> 63 + 9#64).toNat % 64) == hi) = false then some m54
  else if q.getLsbD 63 = true then none
  else if (23#64).slt q = true then some m54
  else if (lo == 0#64) = false then some m54
  else if (m54 &&& 3#64 == 1#64) = false then some m54
  else some (m54 &&& 18446744073709551614#64)

/-- **`.Lel_check_tie`** (`0x1e64`–`0x1ea0`). -/
theorem el_tie {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (m54 hi lo q : BitVec 64)
    (hpc : s.pc = base + 0x1e64#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = m54) (h11 : s.readReg64 .x11 = hi) (h15 : s.readReg64 .x15 = lo)
    (hv0 : s.readVReg128 0#5 = q.zeroExtend 128)
    (kround : ∀ t m, elTie m54 hi lo q = some m → t.pc = base + 0x1de4#64 → ElKeeps s t →
      t.readReg64 .x14 = m → t.readReg64 .x12 = s.readReg64 .x12 →
      t.readVReg128 1#5 = s.readVReg128 1#5 → SepWP (stage2WordsProgram base) tpc t P post)
    (kfb : ∀ t, elTie m54 hi lo q = none → t.pc = base + 0x2174#64 → ElKeeps s t →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1e64
  have hf1 := stage2_fetch base numr_decode_0x1e68
  have hf2 := stage2_fetch base numr_decode_0x1e6c
  have hf3 := stage2_fetch base numr_decode_0x1e70
  have hf4 := stage2_fetch base numr_decode_0x1e74
  have hf5 := stage2_fetch base numr_decode_0x1e78
  have hf6 := stage2_fetch base numr_decode_0x1e7c
  have hf7 := stage2_fetch base numr_decode_0x1e80
  have hf8 := stage2_fetch base numr_decode_0x1e84
  have hf9 := stage2_fetch base numr_decode_0x1e88
  have hf10 := stage2_fetch base numr_decode_0x1e8c
  have hf11 := stage2_fetch base numr_decode_0x1e90
  have hf12 := stage2_fetch base numr_decode_0x1e94
  have hf13 := stage2_fetch base numr_decode_0x1e98
  have hf14 := stage2_fetch base numr_decode_0x1e9c
  have hf15 := stage2_fetch base numr_decode_0x1ea0
  generalize stage2WordsProgram base = prog at *
  wp_step
  cases hb0 : m54.getLsbD 0
  · rw [if_t (by decide : (false == false) = true)]
    exact kround _ m54 (by rw [elTie, hb0]; rfl) (by simp) (by el_keeps) (by el_regs [h14])
      (by el_regs []) (by simp)
  rw [if_f (by decide)]
  wp_step; wp_step; wp_step; wp_step; wp_step
  generalize hsh : m54 <<< ((hi >>> 63 + 9#64).toNat % 64) = sh
  have e1 : elTie m54 hi lo q = if (sh == hi) = false then some m54
      else if q.getLsbD 63 = true then none
      else if (23#64).slt q = true then some m54
      else if (lo == 0#64) = false then some m54
      else if (m54 &&& 3#64 == 1#64) = false then some m54
      else some (m54 &&& 18446744073709551614#64) := by
    simp only [elTie, hb0, hsh, Bool.true_eq_false, if_false]
  cases hs : (sh == hi)
  · rw [if_t (by simp [bne, hs])]
    exact kround _ _ (by rw [e1, hs]; rfl) (by simp) (by el_keeps) (by el_regs [h14])
      (by el_regs []) (by simp)
  rw [if_f (by simp [bne, hs])]
  refine step_fmovXD_at (k := 0x1e7c#64) (a := BitVec.zeroExtend 128 q) (by simp)
    (by simp [hrun]) hf6 rfl (by simp [hv0]) rfl ?_
  wp_step
  simp only [SimdJson.Proofs.NeonSteps.lane64_zero, BitVec.truncate_64_zeroExtend_128]
  cases hq : q.getLsbD 63
  · rw [if_f (by simp)]
    wp_step; wp_step
    cases h23 : (23#64).slt q
    · rw [if_f (by simp)]
      wp_step
      cases hlo : (lo == 0#64)
      · rw [if_t (by simp [h15, hlo])]
        exact kround _ _ (by rw [e1, hs, hq, h23, hlo]; rfl) (by simp) (by el_keeps)
          (by el_regs [h14]) (by el_regs []) (by simp)
      rw [if_f (by simp [h15, hlo])]
      wp_step; wp_step; wp_step
      cases h3 : (m54 &&& 3#64 == 1#64)
      · rw [if_t (by simp [bne, h3])]
        exact kround _ _ (by rw [e1, hs, hq, h23, hlo, h3]; rfl) (by simp) (by el_keeps)
          (by el_regs [h14]) (by el_regs []) (by simp)
      rw [if_f (by simp [bne, h3])]
      wp_step; wp_step
      exact kround _ _ (by rw [e1, hs, hq, h23, hlo, h3]; rfl) (by simp) (by el_keeps)
        (by el_regs [h14]; exact congrArg (m54 &&& ·) (by decide)) (by el_regs []) (by simp)
    · rw [if_t (by simp)]
      exact kround _ _ (by rw [e1, hs, hq, h23]; rfl) (by simp) (by el_keeps)
        (by el_regs [h14]) (by el_regs []) (by simp)
  · rw [if_t (by simp)]
    exact kfb _ (by rw [e1, hs, hq]; rfl) (by simp) (by el_keeps)

theorem cond_lt_cmn54 (x : BitVec 64) :
    ConditionHolds .LT (addsPState64 x 54#64) = x.slt (-54#64) := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]; bv_decide

/-- **`.Lel_have_prod`** (`0x1dc4`–`0x1de0`) and **`.Lel_subnormal`** (`0x1e50`–`0x1e60`). -/
theorem el_head {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (hi lo e0 sb : BitVec 64)
    (hpc : s.pc = base + 0x1dc4#64) (hrun : s.status = .Running)
    (h11 : s.readReg64 .x11 = hi) (h15 : s.readReg64 .x15 = lo) (h12 : s.readReg64 .x12 = e0)
    (hv1 : s.readVReg128 1#5 = sb.zeroExtend 128)
    (kzero : ∀ t, e0.sle (hi >>> 63 ^^^ 1#64) = true → (e0 - (hi >>> 63 ^^^ 1#64)).slt (-54#64) = true →
      t.pc = base + 0x1e18#64 → ElKeeps s t → t.readReg64 .x11 = sb →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kfb : ∀ t, e0.sle (hi >>> 63 ^^^ 1#64) = true → (e0 - (hi >>> 63 ^^^ 1#64)).slt (-54#64) = false →
      t.pc = base + 0x2174#64 → ElKeeps s t → SepWP (stage2WordsProgram base) tpc t P post)
    (kround : ∀ t, e0.sle (hi >>> 63 ^^^ 1#64) = false → lo.ule 1#64 = false →
      t.pc = base + 0x1de4#64 → ElKeeps s t →
      t.readReg64 .x14 = hi >>> ((hi >>> 63 + 9#64).toNat % 64) →
      t.readReg64 .x12 = e0 - (hi >>> 63 ^^^ 1#64) → t.readVReg128 1#5 = s.readVReg128 1#5 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (ktie : ∀ t, e0.sle (hi >>> 63 ^^^ 1#64) = false → lo.ule 1#64 = true →
      t.pc = base + 0x1e64#64 → ElKeeps s t →
      t.readReg64 .x14 = hi >>> ((hi >>> 63 + 9#64).toNat % 64) →
      t.readReg64 .x12 = e0 - (hi >>> 63 ^^^ 1#64) → t.readReg64 .x11 = hi → t.readReg64 .x15 = lo →
      t.readVReg128 0#5 = s.readVReg128 0#5 → t.readVReg128 1#5 = s.readVReg128 1#5 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1dc4
  have hf1 := stage2_fetch base numr_decode_0x1dc8
  have hf2 := stage2_fetch base numr_decode_0x1dcc
  have hf3 := stage2_fetch base numr_decode_0x1dd0
  have hf4 := stage2_fetch base numr_decode_0x1dd4
  have hf5 := stage2_fetch base numr_decode_0x1dd8
  have hf6 := stage2_fetch base numr_decode_0x1ddc
  have hf7 := stage2_fetch base numr_decode_0x1de0
  have hg0 := stage2_fetch base numr_decode_0x1e50
  have hg1 := stage2_fetch base numr_decode_0x1e54
  have hg2 := stage2_fetch base numr_decode_0x1e58
  have hg3 := stage2_fetch base numr_decode_0x1e5c
  have hg4 := stage2_fetch base numr_decode_0x1e60
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  cases hle : e0.sle (hi >>> 63 ^^^ 1#64)
  · rw [if_f (by simp)]
    wp_step; wp_step
    cases hls : lo.ule 1#64
    · exact kround _ hle hls (by simp) (by el_keeps) (by el_regs []) (by el_regs []) (by simp)
    · exact ktie _ hle hls (by simp) (by el_keeps) (by el_regs []) (by el_regs []) (by el_regs [h11])
        (by el_regs [h15]) (by simp) (by simp)
  · rw [if_t (by simp)]
    wp_step; wp_step
    rw [cond_lt_cmn54]
    cases h54 : (e0 - (hi >>> 63 ^^^ 1#64)).slt (-54#64)
    · rw [if_f (by simp)]
      wp_step
      exact kfb _ hle h54 (by simp) (by el_keeps)
    · rw [if_t (by simp)]
      refine step_fmovXD_at (k := 0x1e5c#64) (a := BitVec.zeroExtend 128 sb) (by simp)
        (by simp [hrun]) hg3 rfl (by simp [hv1]) rfl ?_
      wp_step
      exact kzero _ hle h54 (by simp) (by el_keeps)
        (by el_regs [SimdJson.Proofs.NeonSteps.lane64_zero, BitVec.truncate_64_zeroExtend_128])

end SimdJson.Stage2
