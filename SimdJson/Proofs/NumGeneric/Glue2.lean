import SimdJson.Proofs.NumGeneric.Glue1

/-!
# `.Lnum_generic`: `.Lng_end_frac`, `.Lng_frac_done`, and the terminator check (`6:`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem ng_addr_beq (buf : BitVec 64) (a b : Nat) (hnw : buf.toNat + a < 2 ^ 64)
    (hnw' : buf.toNat + b < 2 ^ 64) :
    (buf + BitVec.ofNat 64 a == buf + BitVec.ofNat 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `.Lng_end_frac` (`0x1fb8`): `tbz w15, #1, .Lng_fail; cmp x19, x13; b.eq .Lng_fail;
    b .Lng_checks`. -/
theorem ng_frac_end_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j i1 : Nat) (f r o : Bool)
    (hpc : s.pc = base + 0x1fb8#64) (hrun : s.status = .Running)
    (h15 : s.readReg64 .x15 = ngFl f r o)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h13 : s.readReg64 .x13 = buf + BitVec.ofNat 64 i1)
    (hnw : buf.toNat + j < 2 ^ 64) (hnw' : buf.toNat + i1 < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → (r = false ∨ j = i1) →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x2088#64 → NgK [] s t → r = true → j ≠ i1 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1fb8
  have hf1 := stage2_fetch base numr_decode_0x1fbc
  have hf2 := stage2_fetch base numr_decode_0x1fc0
  have hf3 := stage2_fetch base numr_decode_0x1fc4
  generalize stage2WordsProgram base = prog at *
  wp_step
  rw [ngFl_bit1]
  cases r
  · simp only [beq_self_eq_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) (Or.inl rfl)
  · simp only [Bool.true_beq, Bool.false_eq_true, ite_false]
    wp_step
    wp_step
    rw [ng_addr_beq buf j i1 hnw hnw']
    by_cases hji : j = i1
    · simp only [hji, decide_true, ite_true]
      exact kfail _ (by simp) (by ng_gk_tac) (Or.inr hji)
    · simp only [hji, decide_false, Bool.false_eq_true, ite_false]
      wp_step
      exact kok _ (by simp) (by ng_gk_tac) rfl hji

/-- `.Lng_frac_done` (`0x1fc8`): `cmp x19, x13; b.eq .Lng_fail`. -/
theorem ng_frac_stop_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf : BitVec 64) (j i1 : Nat)
    (hpc : s.pc = base + 0x1fc8#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h13 : s.readReg64 .x13 = buf + BitVec.ofNat 64 i1)
    (hnw : buf.toNat + j < 2 ^ 64) (hnw' : buf.toNat + i1 < 2 ^ 64)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [] s t → j = i1 →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x1fd0#64 → NgK [] s t → j ≠ i1 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1fc8
  have hf1 := stage2_fetch base numr_decode_0x1fcc
  generalize stage2WordsProgram base = prog at *
  wp_step
  wp_step
  rw [ng_addr_beq buf j i1 hnw hnw']
  by_cases hji : j = i1
  · simp only [hji, decide_true, ite_true]
    exact kfail _ (by simp) (by ng_gk_tac) hji
  · simp only [hji, decide_false, Bool.false_eq_true, ite_false]
    exact kok _ (by simp) (by ng_gk_tac) hji

open SimdJson.Model.Stage2 (isTerminator isExpChar isSignChar)

theorem ng_u8_zext (u : UInt8) : u.toBitVec.zeroExtend 64 = BitVec.ofNat 64 u.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ng_term01 (b : Nat) : Stage2Tables.terminator b = 0 ∨ Stage2Tables.terminator b = 1 := by
  unfold Stage2Tables.terminator; split <;> simp

/-- `6:` (`0x2080`): `ldrb w12, [x25, x10]; cbz w12, .Lng_fail`. -/
theorem ng_term_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (tb : BitVec 64) (u : UInt8)
    (hpc : s.pc = base + 0x2080#64) (hrun : s.status = .Running)
    (h25 : s.readReg64 .x25 = tb + 256#64) (h10 : s.readReg64 .x10 = u.toBitVec.zeroExtend 64)
    (hload : SepLoad8 (tb + 256#64 + BitVec.ofNat 64 u.toNat) P
      (BitVec.ofNat 8 (Stage2Tables.terminator u.toNat)))
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x12] s t → isTerminator u = false →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kok : ∀ t, t.pc = base + 0x2088#64 → NgK [.x12] s t → isTerminator u = true →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x2080
  have hf1 := stage2_fetch base numr_decode_0x2084
  generalize stage2WordsProgram base = prog at *
  rw [ng_u8_zext] at h10
  refine step_ldrb_reg hpc hrun hf0 h25 h10 hload rfl ?_
  rcases ng_term01 u.toNat with ht | ht
  · have hc : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 8 (Stage2Tables.terminator u.toNat)))) == 0#64) = true := by simp [ht]
    wp_step
    exact kfail _ (by simp) (by ng_gk_tac) (by simp [isTerminator, ht])
  · have hc : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 8 (Stage2Tables.terminator u.toNat)))) == 0#64) = false := by simp [ht]
    wp_step
    exact kok _ (by simp) (by ng_gk_tac) (by simp [isTerminator, ht])

theorem ng_exp_char (u : UInt8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 u.toBitVec ||| 137438953504#64) == 101#32) =
      isExpChar u := by
  have h : ∀ b : BitVec 8, (BitVec.truncate 32 (BitVec.zeroExtend 64 b ||| 137438953504#64) ==
      101#32) = (b == 0x65#8 || b == 0x45#8) := by
    intro b; bv_decide
  rw [h]; unfold isExpChar
  rw [Bool.eq_iff_iff]; simp [← UInt8.toBitVec_inj]

theorem ng_sign_char (u : UInt8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u.toBitVec - 43#32) &&&
      18446744065119617021#64) == 0#32) = isSignChar u := by
  have h : ∀ b : BitVec 8, (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - 43#32) &&&
      18446744065119617021#64) == 0#32) = (b == 0x2b#8 || b == 0x2d#8) := by
    intro b; bv_decide
  rw [h]; unfold isSignChar
  rw [Bool.eq_iff_iff]; simp [← UInt8.toBitVec_inj]

theorem ng_minus_char (u : UInt8) : (u.toBitVec.zeroExtend 32 == 45#32) = (u == 0x2d) := by
  have h : ∀ b : BitVec 8, (b.zeroExtend 32 == 45#32) = (b == 0x2d#8) := by
    intro b; bv_decide
  rw [h]; rw [Bool.eq_iff_iff]; simp [← UInt8.toBitVec_inj]

/-- `ldr xt, [xn, #imm]`. -/
theorem ng_gen_step_ldr64 {prog : Program} {target_pc : BitVec 64}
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

/-- The parked exponent sign `v4` (`fmov d4, x12`). -/
def ng_negV (b : Bool) : BitVec 128 := if b then 1#128 else 0#128

/-- `4:` (`0x1fd0`): an exponent marker? then its sign, up to the exponent loop. -/
theorem ng_exp_start_seg {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (P : SepProp) (buf tb : BitVec 64) (n j : Nat) (u u1 : UInt8)
    (f r o : Bool)
    (hpc : s.pc = base + 0x1fd0#64) (hrun : s.status = .Running)
    (h10 : s.readReg64 .x10 = u.toBitVec.zeroExtend 64)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 n) (h7 : s.readReg64 .x7 = tb)
    (h15 : s.readReg64 .x15 = ngFl f r o)
    (hj : j < n) (hnw : buf.toNat + n < 2 ^ 64)
    (hload : j + 1 < n → SepLoad8 (buf + BitVec.ofNat 64 (j + 1)) P u1.toBitVec)
    (hload14 : SepLoad64 (tb + 13352#64) P (BitVec.ofNat 64 1000000000000000))
    (knoexp : ∀ t, t.pc = base + 0x2080#64 → NgK [.x12] s t → isExpChar u = false →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgK [.x12, .x15, .x19] s t → isExpChar u = true →
      n ≤ j + 1 → SepWP (stage2WordsProgram base) tpc t P post)
    (kexp : ∀ t, t.pc = base + 0x2014#64 → NgK [.x10, .x12, .x13, .x14, .x15, .x19] s t →
      isExpChar u = true → j + 1 < n → t.readReg64 .x15 = ngFl true r o →
      t.readReg64 .x19 = buf + BitVec.ofNat 64 (if isSignChar u1 then j + 2 else j + 1) →
      t.readReg64 .x13 = buf + BitVec.ofNat 64 (if isSignChar u1 then j + 2 else j + 1) →
      t.readReg64 .x12 = BitVec.ofNat 64 0 →
      t.readReg64 .x14 = BitVec.ofNat 64 1000000000000000 →
      t.readVReg128 4#5 = ng_negV (u1 == 0x2d) →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hf0 := stage2_fetch base numr_decode_0x1fd0
  have hf1 := stage2_fetch base numr_decode_0x1fd4
  have hf2 := stage2_fetch base numr_decode_0x1fd8
  have hf3 := stage2_fetch base numr_decode_0x1fdc
  have hf4 := stage2_fetch base numr_decode_0x1fe0
  have hf5 := stage2_fetch base numr_decode_0x1fe4
  have hf6 := stage2_fetch base numr_decode_0x1fe8
  have hf7 := stage2_fetch base numr_decode_0x1fec
  have hf8 := stage2_fetch base numr_decode_0x1ff0
  have hf9 := stage2_fetch base numr_decode_0x1ff4
  have hf10 := stage2_fetch base numr_decode_0x1ff8
  have hf11 := stage2_fetch base numr_decode_0x1ffc
  have hf12 := stage2_fetch base numr_decode_0x2000
  have hf13 := stage2_fetch base numr_decode_0x2004
  have hf14 := stage2_fetch base numr_decode_0x2008
  have hf15 := stage2_fetch base numr_decode_0x200c
  have hf16 := stage2_fetch base numr_decode_0x2010
  generalize stage2WordsProgram base = prog at *
  wp_step; wp_step; wp_step
  simp only [bne, ng_exp_char]
  cases he : isExpChar u
  · simp only [Bool.not_false, ite_true]
    exact knoexp _ (by simp) (by ng_gk_tac) he
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    wp_step; wp_step; wp_step; wp_step
    rw [ng_addr_succ, ngFl_or1, ng_addr_ule buf (j+1) n hnw (by omega)]
    by_cases hn : j + 1 < n
    · simp only [show decide (n ≤ j + 1) = false from (by simp; omega), Bool.false_eq_true, ite_false]
      refine ng_gen_step_ldrb (by simp) (by simp [hrun]) hf7 (by regs_simp []) (hload hn) rfl ?_
      wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
      refine ng_gen_step_ldr64 (by simp) (by simp [hrun]) hf16 (by regs_simp [h7, State.readReg64_writeVReg128]) hload14 rfl ?_
      simp only [bne, ng_minus_char, ng_sign_char]
      have hes : ∀ x : BitVec 64, (if ¬ isSignChar u1 = true then buf + BitVec.ofNat 64 (j + 1)
          else buf + BitVec.ofNat 64 (j + 1) + 1#64) =
          buf + BitVec.ofNat 64 (if isSignChar u1 then j + 2 else j + 1) := by
        intro _; cases isSignChar u1 <;> simp [ng_addr_succ]
      rw [hes 0#64]
      refine kexp _ (by simp) (by ng_gk_tac) he hn (by regs_simp [State.readReg64_writeVReg128])
        (by regs_simp [State.readReg64_writeVReg128]) (by regs_simp [State.readReg64_writeVReg128])
        (by regs_simp [State.readReg64_writeVReg128]) (by regs_simp [State.readReg64_writeVReg128]) ?_
      simp [ng_negV]
    · simp only [show decide (n ≤ j + 1) = true from (by simp; omega), ite_true]
      exact kfail _ (by simp) (by ng_gk_tac) he (by omega)

end SimdJson.Stage2
