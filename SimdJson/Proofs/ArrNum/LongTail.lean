import SimdJson.Proofs.ArrNum.ExpTail

/-!
# The array number handler: the long fraction tail (`0x58c`, label `20:` at `0x6c0`)

`cmp w10, #','; b.ne 20f; 21: …` then at `20:` `cmp w10, #']'; b.eq 22f;
ldrb w15, [x25, x10]; cbnz w15, 23f; orr w15, w10, #0x20; cmp w15, #'e'; b.ne .Lfail` and on
into the exponent parser `6:`. This is `fastFracTail … true`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp fastFracTail isTerminator isExpChar
  FastScan FastResult fastScan_eq_mant)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem an_fracL_scan (c : Call) (p sig f q : Nat) (hm : fastMant (numRd c) p = .frac true sig f q) :
    fastScan (numRd c) p =
      if isTerminator (numRd c q) then .el sig (-(f : Int)) q
      else if isExpChar (numRd c q) then fastExp (numRd c) sig (-(f : Int)) q else .fail := by
  rw [fastScan_eq_mant, hm]; rfl

set_option maxHeartbeats 1000000 in
theorem an_long_tail (hEl : ElRoutineStatement) (hGen : GenericRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig f q : Nat)
    (hpc : s.pc = base + 0x58c#64) (hk : AnKeeps s₀ s)
    (hm : fastMant (numRd c) p = .frac true sig f q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)))
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q)
    (hx10 : s.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hp := hctx.p_lt
  have hwf := hctx.wf
  have hrun := hk.1
  have hB := an_mant_fracL _ _ _ _ _ hm
  have hsig : sig < 2 ^ 64 := Nat.lt_of_lt_of_le hB.1 (by decide)
  have hS := an_fracL_scan c p sig f q hm
  have hel : isTerminator (numRd c q) = true → fastScan (numRd c) p = .el sig (-(f : Int)) q :=
    fun ht => by rw [hS, if_pos ht]
  have h25 : s.readReg64 .x25 = c.tables + 256#64 := (hk.2.2.1 .x25 (by simp)).trans hctx.inv.x25
  have he1 : -2 ^ 63 ≤ -(f : Int) := by omega
  have he2 : -(f : Int) < 2 ^ 63 := by omega
  have hf0 := stage2_fetch base an_decode_0x58c
  have hf1 := stage2_fetch base an_decode_0x590
  unfold Run
  wp_step
  wp_step
  by_cases hc : numRd c q = 0x2c
  · have hF := hel (by rw [hc]; exact an_term_comma)
    rw [if_neg (by rw [hc]; decide)]
    exact an_el21 hEl base c entry σ d s₀ r p hctx _ sig _ (by simp) (by an_keeps hk)
      (by regs_simp [hx14]) hsig (by regs_simp [hx13]) he1 he2 (by regs_simp [hx11])
      (an_el_hnone hctx hF) (an_el_hJ_comma hctx hF hc)
  rw [if_pos (an_bne32 _ 44 (an_ne_toNat hc) (by decide))]
  have hf2 := stage2_fetch base an_decode_0x6c0
  have hf3 := stage2_fetch base an_decode_0x6c4
  wp_step
  wp_step
  by_cases hd : numRd c q = 0x5d
  · have hF := hel (by rw [hd]; exact an_term_close)
    rw [if_pos (by rw [hd]; decide)]
    exact an_el22 hEl base c entry σ d s₀ r p hctx _ sig _ (by simp) (by an_keeps hk)
      (by regs_simp [hx14]) hsig (by regs_simp [hx13]) he1 he2 (by regs_simp [hx11])
      (an_el_hnone hctx hF) (an_el_hJ_close hctx hF hd)
  rw [if_neg (an_nbeq32 _ 93 (an_ne_toNat hd) (by decide))]
  have hf4 := stage2_fetch base an_decode_0x6c8
  have hf5 := stage2_fetch base an_decode_0x6cc
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf4 (by regs_simp [h25])
    (by regs_simp [hx10]; apply BitVec.eq_of_toNat_eq; simp)
    (load_term base c entry d (numRd c q).toNat (UInt8.toNat_lt _)) rfl ?_
  have ht01 : Stage2Tables.terminator (numRd c q).toNat = 0 ∨
      Stage2Tables.terminator (numRd c q).toNat = 1 := by
    unfold Stage2Tables.terminator; split <;> simp
  rcases ht01 with ht | ht
  · rw [ht]
    wp_step
    have hTf : isTerminator (numRd c q) = false := by simp [isTerminator, ht]
    have hf6 := stage2_fetch base an_decode_0x6d0
    have hf7 := stage2_fetch base an_decode_0x6d4
    have hf8 := stage2_fetch base an_decode_0x6d8
    wp_step
    wp_step
    wp_step
    rw [an_exp_cond]
    by_cases he : isExpChar (numRd c q) = true
    · rw [he]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hS' : fastScan (numRd c) p = fastExp (numRd c) sig (-(f : Int)) q := by
        rw [hS, if_neg (by simp [hTf]), if_pos he]
      exact an_exp_tail hEl hGen base c entry σ d s₀ r p hctx _ sig _ q (by simp)
        (by an_keeps hk) (by regs_simp [hx12]) hB.2.2.2 (by regs_simp [hx14]) hsig
        (by regs_simp [hx13]) (by omega) (by omega) (by regs_simp [hx11]) hS'
    · have he' : isExpChar (numRd c q) = false := by simpa using he
      rw [he']
      simp only [Bool.not_false, ite_true]
      have hfl : fastScan (numRd c) p = .fail := by
        rw [hS, if_neg (by simp [hTf]), if_neg (by simp [he'])]
      rw [hctx.none_of (an_fail_fast c hwf p hp (an_fast_fail hfl))]
      exact an_fail_at hctx (by an_keeps hk) (by simp [Stage2Labels.fail])
  · rw [ht]
    wp_step
    have hF := hel (by simp [isTerminator, ht])
    exact an_el23 hEl base c entry σ d s₀ r p hctx _ sig _ (by simp) (by an_keeps hk)
      (by regs_simp [hx14]) hsig (by regs_simp [hx13]) he1 he2 (by regs_simp [hx11])
      (an_el_hnone hctx hF) (an_el_hJ_cont hctx hF)

end SimdJson.Stage2
