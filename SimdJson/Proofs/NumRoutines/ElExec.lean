import SimdJson.Proofs.NumRoutines.Decodes
import SimdJson.Proofs.NumRoutines.ElTable

/-!
# `.Leisel_lemire_fast`: symbolic execution, segment by segment

Each segment is stated in continuation-passing style over abstract bit-vector register values;
`ElKeeps s t` says that `t` differs from `s` only in `x10`–`x15`, `v0`–`v2`, the flags and the pc.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- What the routine leaves unchanged (it writes `x10`–`x15`, `d0`–`d2` and the flags only). -/
structure ElKeeps (s t : State) : Prop where
  run : t.status = .Running
  sp : t.sp = s.sp
  regs : ∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15] → t.readReg64 r = s.readReg64 r
  vregs : ∀ i : BitVec 5, 3 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i

theorem ElKeeps.trans {s t u : State} (h1 : ElKeeps s t) (h2 : ElKeeps t u) : ElKeeps s u :=
  ⟨h2.run, h2.sp.trans h1.sp, fun r hr => (h2.regs r hr).trans (h1.regs r hr),
    fun i hi => (h2.vregs i hi).trans (h1.vregs i hi)⟩

theorem vreg_ne_of_ge3 {i : BitVec 5} (hi : 3 ≤ i.toNat) : i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hi

/-- Discharge `ElKeeps s t` for a symbolic `t` built from `s` by register writes. -/
macro "el_keeps" : tactic => `(tactic| (
  refine ⟨by simp [*], by simp, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a10, a11, a12, a13, a14, a15⟩ := hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState, State.readReg64_writeVReg128,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a11, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
  · intro i hi
    obtain ⟨v0, v1, v2⟩ := vreg_ne_of_ge3 hi
    simp [v0, v1, v2]))

/-- `readReg64` through `writeReg64` / `writeVReg128` / `setPC` chains. -/
macro "el_regs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (regs_simp [State.readReg64_writeVReg128, $ts,*]))

theorem cond_lt_cmn (x : BitVec 64) :
    ConditionHolds .LT (addsPState64 x 342#64) = x.slt (-342#64) := by
  simp only [ConditionHolds, addsPState64, AddWithCarry64]; bv_decide

/-- **Segment 1** (`0x1d60`–`0x1d74`): sign bit, zero significand, exponent range. -/
theorem el_seg1 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (sig e n : BitVec 64)
    (hpc : s.pc = base + 0x1d60#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = sig) (h10 : s.readReg64 .x10 = e) (h11 : s.readReg64 .x11 = n)
    (kzero : ∀ t, t.pc = base + 0x1e18#64 → ElKeeps s t → t.readReg64 .x11 = n <<< 63 →
      (sig = 0#64 ∨ e.slt (-342#64) = true) → SepWP (stage2WordsProgram base) tpc t P post)
    (kfail : ∀ t, t.pc = base + 0x19d4#64 → ElKeeps s t → sig ≠ 0#64 →
      e.slt (-342#64) = false → (308#64).slt e = true → SepWP (stage2WordsProgram base) tpc t P post)
    (kmain : ∀ t, t.pc = base + 0x1d78#64 → ElKeeps s t → t.readReg64 .x11 = n <<< 63 →
      t.readReg64 .x14 = sig → t.readReg64 .x10 = e → sig ≠ 0#64 →
      e.slt (-342#64) = false → (308#64).slt e = false →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1d60
  have hf1 := stage2_fetch base numr_decode_0x1d64
  have hf2 := stage2_fetch base numr_decode_0x1d68
  have hf3 := stage2_fetch base numr_decode_0x1d6c
  have hf4 := stage2_fetch base numr_decode_0x1d70
  have hf5 := stage2_fetch base numr_decode_0x1d74
  generalize stage2WordsProgram base = prog at *
  by_cases hs : sig = 0#64
  · subst hs
    sym_block
    refine kzero _ (by simp) (by el_keeps) (by regs_simp []) (Or.inl rfl)
  sym_block
  wp_step
  rw [cond_lt_cmn]
  cases hlt : e.slt (-342#64)
  · simp only [Bool.false_eq_true, ite_false]
    cases hgt : (308#64).slt e
    · sym_block
      exact kmain _ (by simp) (by el_keeps) (by regs_simp []) (by regs_simp [h14]) (by regs_simp [h10]) hs hlt hgt
    · sym_block
      exact kfail _ (by simp) (by el_keeps) hs hlt hgt
  · simp only [ite_true]
    rw [show base + 7704#64 = base + 0x1e18#64 from rfl]
    exact kzero _ (by simp) (by el_keeps) (by regs_simp []) (Or.inr hlt)

/-- `ldr xt, [xn, #imm]`. -/
theorem step_ldr64_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad64 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `umulh`. -/
abbrev umulh64 (a b : BitVec 64) : BitVec 64 := ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64

/-- `lsl x, x, clz x`. -/
abbrev normBV (x : BitVec 64) : BitVec 64 := x <<< (x.clz.toNat % 64)

/-- **Segment 2** (`0x1d78`–`0x1db4`): normalisation, binary exponent, table load, first
    product. -/
theorem el_seg2 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (sig e sb tb thi : BitVec 64)
    (hpc : s.pc = base + 0x1d78#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = sig) (h10 : s.readReg64 .x10 = e) (h11 : s.readReg64 .x11 = sb)
    (h7 : s.readReg64 .x7 = tb) (hload : SepLoad64 (tb + 8192#64 + (e <<< 4)) P thi)
    (k : ∀ t, t.pc = base + 0x1db8#64 → ElKeeps s t →
      t.readReg64 .x14 = normBV sig →
      t.readReg64 .x15 = (normBV sig) * thi →
      t.readReg64 .x11 = umulh64 (normBV sig) thi →
      t.readReg64 .x12 = (e * 217706#64).sshiftRight 16 + 1087#64 - sig.clz →
      t.readVReg128 0#5 = e.zeroExtend 128 → t.readVReg128 1#5 = sb.zeroExtend 128 →
      t.readVReg128 2#5 = (tb + 8192#64 + (e <<< 4)).zeroExtend 128 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1d78
  have hf1 := stage2_fetch base numr_decode_0x1d7c
  have hf2 := stage2_fetch base numr_decode_0x1d80
  have hf3 := stage2_fetch base numr_decode_0x1d84
  have hf4 := stage2_fetch base numr_decode_0x1d88
  have hf5 := stage2_fetch base numr_decode_0x1d8c
  have hf6 := stage2_fetch base numr_decode_0x1d90
  have hf7 := stage2_fetch base numr_decode_0x1d94
  have hf8 := stage2_fetch base numr_decode_0x1d98
  have hf9 := stage2_fetch base numr_decode_0x1d9c
  have hf10 := stage2_fetch base numr_decode_0x1da0
  have hf11 := stage2_fetch base numr_decode_0x1da4
  have hf12 := stage2_fetch base numr_decode_0x1da8
  have hf13 := stage2_fetch base numr_decode_0x1dac
  have hf14 := stage2_fetch base numr_decode_0x1db0
  have hf15 := stage2_fetch base numr_decode_0x1db4
  generalize stage2WordsProgram base = prog at *
  refine SimdJson.Proofs.NeonSteps.step_fmovDX (by simp [hpc]) hrun hf0 rfl ?_
  sym_block
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  refine step_ldr64_off (a := tb + 8192#64 + e <<< 4) (by simp) (by simp [hrun]) hf12 (by el_regs [])
    (by rw [BitVec.add_zero]; exact hload) rfl ?_
  wp_step; wp_step; wp_step
  exact k _ (by simp) (by el_keeps) (by el_regs []) (by el_regs []) (by el_regs [])
    (by el_regs []) (by simp) (by simp) (by simp)

theorem umulh64_fold (a b : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) = umulh64 a b :=
  rfl

theorem awc_c (a b : BitVec 64) : (AddWithCarry64 a b false).snd.c = (a + b).ult a :=
  conditionHolds_cs_adds64 a b

/-- `adds lo, lo1, sec; adc hi, hi1, xzr`, then the second ambiguity test: `none` is the exact
    fallback, `some (hi, lo)` the product the routine continues with. -/
def elProd2 (i lo1 hi1 tlo : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if (hi1 &&& 511#64 == 511#64) = true then
    let sec := umulh64 i tlo
    let lo := lo1 + sec
    let hi := hi1 + (if (lo1 + sec).ult lo1 = true then 1#64 else 0#64)
    if (hi &&& 511#64 == 511#64) = true ∧ (lo + 2#64).ult lo = true then none else some (hi, lo)
  else some (hi1, lo1)

/-- **Segment 3** (`0x1db8`–`0x1dc0`, `.Lel_second_prod`): the optional second product. -/
theorem el_seg3 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (i lo1 hi1 ad tlo : BitVec 64)
    (hpc : s.pc = base + 0x1db8#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = i) (h15 : s.readReg64 .x15 = lo1) (h11 : s.readReg64 .x11 = hi1)
    (hv2 : s.readVReg128 2#5 = ad.zeroExtend 128) (hload : SepLoad64 (ad + 8#64) P tlo)
    (kprod : ∀ t hi lo, elProd2 i lo1 hi1 tlo = some (hi, lo) → t.pc = base + 0x1dc4#64 →
      ElKeeps s t → t.readReg64 .x11 = hi → t.readReg64 .x15 = lo → t.readReg64 .x14 = i →
      t.readReg64 .x12 = s.readReg64 .x12 → t.readVReg128 0#5 = s.readVReg128 0#5 →
      t.readVReg128 1#5 = s.readVReg128 1#5 → SepWP (stage2WordsProgram base) tpc t P post)
    (kfb : ∀ t, elProd2 i lo1 hi1 tlo = none → t.pc = base + 0x2174#64 → ElKeeps s t →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1db8
  have hf1 := stage2_fetch base numr_decode_0x1dbc
  have hf2 := stage2_fetch base numr_decode_0x1dc0
  have hg0 := stage2_fetch base numr_decode_0x1e24
  have hg1 := stage2_fetch base numr_decode_0x1e28
  have hg2 := stage2_fetch base numr_decode_0x1e2c
  have hg3 := stage2_fetch base numr_decode_0x1e30
  have hg4 := stage2_fetch base numr_decode_0x1e34
  have hg5 := stage2_fetch base numr_decode_0x1e38
  have hg6 := stage2_fetch base numr_decode_0x1e3c
  have hg7 := stage2_fetch base numr_decode_0x1e40
  have hg8 := stage2_fetch base numr_decode_0x1e44
  have hg9 := stage2_fetch base numr_decode_0x1e48
  have hg10 := stage2_fetch base numr_decode_0x1e4c
  generalize stage2WordsProgram base = prog at *
  cases heq : (hi1 &&& 511#64 == 511#64)
  · have hp : elProd2 i lo1 hi1 tlo = some (hi1, lo1) := by simp [elProd2, heq]
    wp_step; wp_step; wp_step
    exact kprod _ _ _ hp (by simp) (by el_keeps) (by el_regs [h11]) (by el_regs [h15])
      (by el_regs [h14]) (by el_regs []) (by simp) (by simp)
  wp_step; wp_step; wp_step
  refine step_fmovXD_at (k := 0x1e24#64) (a := BitVec.zeroExtend 128 ad) (by simp)
    (by simp [hrun]) hg0 rfl (by simp [hv2]) rfl ?_
  refine step_ldr64_off (a := ad) (by simp) (by simp [hrun]) hg1
    (by simp [SimdJson.Proofs.NeonSteps.lane64_zero]) hload rfl ?_
  wp_step; wp_step; wp_step; wp_step; wp_step
  simp only [umulh64_fold, awc_c]
  generalize hH : (hi1 + if (lo1 + umulh64 i tlo).ult lo1 = true then 1#64 else 0#64) = H
  generalize hL : lo1 + umulh64 i tlo = L
  have hdef : elProd2 i lo1 hi1 tlo =
      if (H &&& 511#64 == 511#64) = true ∧ (L + 2#64).ult L = true then none else some (H, L) := by
    simp only [elProd2, heq, if_true, ← hL, ← hH]
  cases h2 : (H &&& 511#64 == 511#64)
  · have hp : elProd2 i lo1 hi1 tlo = some (H, L) := by rw [hdef, h2]; simp
    wp_step
    rw [if_pos (by simp [bne, h2])]
    exact kprod _ _ _ hp (by simp) (by el_keeps) (by el_regs []) (by el_regs [])
      (by el_regs [h14]) (by el_regs []) (by simp) (by simp)
  wp_step; wp_step
  cases h3 : (L + 2#64).ult L
  · have hp : elProd2 i lo1 hi1 tlo = some (H, L) := by rw [hdef, h2, h3]; simp
    wp_step; wp_step
    exact kprod _ _ _ hp (by simp) (by el_keeps) (by el_regs []) (by el_regs [])
      (by el_regs [h14]) (by el_regs []) (by simp) (by simp)
  · have hp : elProd2 i lo1 hi1 tlo = none := by rw [hdef, h2, h3]; simp
    wp_step
    exact kfb _ hp (by simp) (by el_keeps)

end SimdJson.Stage2