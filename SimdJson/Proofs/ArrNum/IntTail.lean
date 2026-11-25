import SimdJson.Proofs.ArrNum.Ctx
import SimdJson.Proofs.ArrNum.Decodes

/-!
# The array number handler: the integer tail (label `50:`, `0x368`)

`cmp x11, #0; cneg x15, x14, ne`, then by the byte after the digits: `,` → store and
`ARR_COMMA_VALUE`; `]` → store, `add x2, x2, #4; b .Larr_close`; a terminator → store,
`b .Larray_continue`; `e`/`E` → `mov x13, #0; b 6f`; else `.Lfail`. This is `fastIntTail`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastIntTail fastMant isTerminator isExpChar
  fastScan_eq_mant Mant)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem AnKeeps.write {s₀ t : State} (h : AnKeeps s₀ t) (r : Reg) (v : BitVec 64)
    (hr : r ∈ [Reg.x10, .x11, .x12, .x13, .x14, .x15, .x30]) :
    AnKeeps s₀ (t.writeReg64 r v) := by
  have hsp : r ≠ Reg.sp := by intro e; subst e; simp at hr
  refine ⟨by simp [h.1], by simp [h.2.1, hsp], fun r' hr' => ?_, fun i hi => by simp [h.2.2.2 i hi]⟩
  have hne : r' ≠ r := by intro e; subst e; exact hr' hr
  rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hne]
  exact h.2.2.1 r' hr'

theorem AnKeeps.pc {s₀ t : State} (h : AnKeeps s₀ t) (pc : BitVec 64) : AnKeeps s₀ (t.setPC pc) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr],
    fun i hi => by simp [h.2.2.2 i hi]⟩

theorem AnKeeps.pstate {s₀ t : State} (h : AnKeeps s₀ t) (ps : PState) :
    AnKeeps s₀ (t.setPState ps) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr],
    fun i hi => by simp [h.2.2.2 i hi]⟩

/-- `AnKeeps s₀ t` for a state `t` built from one satisfying `h` by scratch writes. -/
macro "an_keeps " h:term : tactic =>
  `(tactic| (repeat (first | with_reducible exact $h | with_reducible refine AnKeeps.pc ?_ _ |
    with_reducible refine AnKeeps.pstate ?_ _ |
    with_reducible refine AnKeeps.write ?_ _ _ (by simp))))

theorem an_bne32 (b : UInt8) (k : Nat) (h : b.toNat ≠ k) (hk : k < 256) :
    (BitVec.zeroExtend 32 b.toBitVec != BitVec.ofNat 32 k) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro he
  have := congrArg BitVec.toNat he
  have hb := b.toNat_lt
  simp at this
  omega

theorem an_ne_toNat {b k : UInt8} (h : b ≠ k) : b.toNat ≠ k.toNat :=
  fun e => h (UInt8.toNat_inj.mp e)

theorem an_exp_cond (b : UInt8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b.toBitVec ||| 137438953504#64) != 101#32) =
      !isExpChar b := by
  have h : ∀ x : BitVec 8,
      (BitVec.truncate 32 (BitVec.zeroExtend 64 x ||| 137438953504#64) != 101#32) =
        !(x == 101#8 || x == 69#8) := by
    intro x; bv_decide
  rw [h]
  simp only [isExpChar, SimdJson.Stage2.NumMant.beq_toBitVec]
  rfl

theorem an_setPC_setPC (t : State) (x y : BitVec 64) : (t.setPC x).setPC y = t.setPC y := by
  cases t; rfl

theorem an_except_setPC {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S}
    {d : Data} {t : State} (x : BitVec 64) (h : InvExceptPC base c entry cont σ d t) :
    InvExceptPC base c entry cont σ d (t.setPC x) := by
  unfold InvExceptPC at *
  rw [an_setPC_setPC]
  exact h

/-- `x15` after `cmp x11, #0; cneg x15, x14, ne` is the integer's tape word. -/
theorem an_int_word (c : Call) (p v : Nat) :
    (numberWords (.int (if numRd c p == 0x2d then -(v : Int) else v))).2.toBitVec =
      (if (negBit (numRd c) p == 0#64) = true then BitVec.ofNat 64 v else -BitVec.ofNat 64 v) := by
  simp only [numberWords, negBit]
  by_cases h : numRd c p == 0x2d
  · simp only [h, ite_true]
    simp [UInt64.ofInt]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [h, Bool.false_eq_true, ite_false]
    simp [UInt64.ofInt]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem an_term_comma : isTerminator 0x2c = true := by decide
theorem an_term_close : isTerminator 0x5d = true := by decide

/-- The model on an integer mantissa. -/
theorem an_int_model (c : Call) (p v q : Nat) (hm : fastMant (numRd c) p = .int v q) :
    (isTerminator (numRd c q) = true → fastNumber (inputOf c.input) (numRd c) p =
      .emit (.int (if numRd c p == 0x2d then -(v : Int) else v)) q) ∧
    (isTerminator (numRd c q) = false → isExpChar (numRd c q) = false →
      fastNumber (inputOf c.input) (numRd c) p = .fail) ∧
    (isExpChar (numRd c q) = true →
      fastScan (numRd c) p = SimdJson.Model.Stage2.fastExp (numRd c) v 0 q) := by
  have hs : fastScan (numRd c) p = fastIntTail (numRd c) v q := by
    rw [fastScan_eq_mant, hm]; rfl
  refine ⟨fun ht => ?_, fun ht he => ?_, fun he => ?_⟩
  · unfold fastNumber; rw [hs]; simp [fastIntTail, ht]
  · unfold fastNumber; rw [hs]; simp [fastIntTail, ht, he]
  · rw [hs]
    have ht : isTerminator (numRd c q) = false := by
      have h2 : numRd c q = 0x65 ∨ numRd c q = 0x45 := by
        simpa [isExpChar] using he
      rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    simp [fastIntTail, ht, he]

theorem an_int_tail (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (v q : Nat)
    (hpc : s.pc = base + 0x368#64) (hk : AnKeeps s₀ s) (hm : fastMant (numRd c) p = .int v q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 v) (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx13 : s.readReg64 .x13 = (numRd c q).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q)
    (hexp : isExpChar (numRd c q) = true → ∀ s' : State, s'.pc = base + 0x6dc#64 →
      AnKeeps s₀ s' → s'.readReg64 .x14 = BitVec.ofNat 64 v →
      s'.readReg64 .x13 = BitVec.ofInt 64 0 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x11 = negBit (numRd c) p →
      Run base c entry r s' (LiveMemory base c entry d)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hp := hctx.p_lt
  have hf0 := stage2_fetch base an_decode_0x368
  have hf1 := stage2_fetch base an_decode_0x36c
  have hf2 := stage2_fetch base an_decode_0x370
  have hf3 := stage2_fetch base an_decode_0x374
  have hrun := hk.1
  unfold Run
  wp_step
  wp_step
  wp_step
  wp_step
  have hinv0 := hctx.inv
  have hk1 := hinv0.ok.k_pos
  have hkn := hinv0.ok.k_le
  have hval := hinv0.ok.value_at p (Or.inl rfl)
  have hwf := hctx.wf
  have hw := an_int_word c p v
  have hM := an_int_model c p v q hm
  generalize hz : (if numRd c p == 0x2d then -(v : Int) else v) = z at hw hM
  have h20 : s.readReg64 .x20 = (numberWords (.int z)).1.toBitVec :=
    (hk.2.2.1 .x20 (by simp)).trans (hinv0.x20.trans rfl)
  have h25 : s.readReg64 .x25 = c.tables + 256#64 := (hk.2.2.1 .x25 (by simp)).trans hinv0.x25
  by_cases hc : numRd c q = 0x2c
  · -- `,`
    have hcond : ¬ ((BitVec.zeroExtend 32 (numRd c q).toBitVec != 44#32) = true) := by
      rw [hc]; decide
    rw [if_neg hcond]
    have hT : isTerminator (numRd c q) = true := by rw [hc]; exact an_term_comma
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    refine an_stp_push base c entry σ d _ 0x378#64 20#5 15#5 (.int z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x378)
      (by regs_simp [h20]) (by regs_simp [hw]) ?_
    · an_keeps hk
    · intro t htpc htinv _
      exact an_after_comma base c entry σ _ t r 0x37c#64 p (.int z) q hwf hctx.cls
        (by simp only [htpc, BitVec.reduceAdd]) (by simpa using stage2_fetch base an_decode_0x37c)
        (by simpa using stage2_fetch base an_decode_0x380)
        (by simpa using stage2_fetch base an_decode_0x384)
        (by simpa using stage2_fetch base an_decode_0x388)
        (by simpa using stage2_fetch base an_decode_0x38c)
        (by simpa using stage2_fetch base an_decode_0x390)
        (by simpa using stage2_fetch base an_decode_0x394) htinv hN hc hctx.res hctx.cont
  have hcond : (BitVec.zeroExtend 32 (numRd c q).toBitVec != 44#32) = true := by
    exact an_bne32 _ 44 (an_ne_toNat hc) (by decide)
  rw [if_pos hcond]
  have hf4 := stage2_fetch base an_decode_0x398
  have hf5 := stage2_fetch base an_decode_0x39c
  wp_step
  wp_step
  by_cases hd : numRd c q = 0x5d
  · -- `]`
    have hcond : ¬ ((BitVec.zeroExtend 32 (numRd c q).toBitVec != 93#32) = true) := by
      rw [hd]; decide
    rw [if_neg hcond]
    have hT : isTerminator (numRd c q) = true := by rw [hd]; exact an_term_close
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    refine an_stp_push base c entry σ d _ 0x3a0#64 20#5 15#5 (.int z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x3a0)
      (by regs_simp [h20]) (by regs_simp [hw]) ?_
    · an_keeps hk
    · intro t htpc htinv _
      exact an_after_close base c entry σ _ t r 0x3a4#64 _ p (.int z) q hwf hctx.cls
        (by simp only [htpc, BitVec.reduceAdd]) (by simpa using stage2_fetch base an_decode_0x3a4)
        (by simpa using stage2_fetch base an_decode_0x3a8) (by simp [Stage2Labels.arr_close])
        htinv hN hd hctx.res hctx.cont
  have hcond : (BitVec.zeroExtend 32 (numRd c q).toBitVec != 93#32) = true := by
    exact an_bne32 _ 93 (an_ne_toNat hd) (by decide)
  rw [if_pos hcond]
  have hf6 := stage2_fetch base an_decode_0x3ac
  have hf7 := stage2_fetch base an_decode_0x3b0
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf6 (by regs_simp [h25])
    (by regs_simp [hx13]; apply BitVec.eq_of_toNat_eq; simp)
    (load_term base c entry d (numRd c q).toNat (UInt8.toNat_lt _)) rfl ?_
  have ht01 : Stage2Tables.terminator (numRd c q).toNat = 0 ∨
      Stage2Tables.terminator (numRd c q).toNat = 1 := by
    unfold Stage2Tables.terminator; split <;> simp
  rcases ht01 with ht | ht
  · rw [ht]
    wp_step
    have hTf : isTerminator (numRd c q) = false := by simp [isTerminator, ht]
    have hf8 := stage2_fetch base an_decode_0x3bc
    have hf9 := stage2_fetch base an_decode_0x3c0
    have hf10 := stage2_fetch base an_decode_0x3c4
    wp_step
    wp_step
    wp_step
    rw [an_exp_cond]
    by_cases he : isExpChar (numRd c q) = true
    · rw [he]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hf11 := stage2_fetch base an_decode_0x3c8
      have hf12 := stage2_fetch base an_decode_0x3cc
      wp_step
      refine step_b (by simp) (by simp [hrun]) hf12 ?_
      exact hexp he _ (by simp) (by an_keeps hk) (by regs_simp [hx14]) (by regs_simp [])
        (by regs_simp [hx12]) (by regs_simp [hx11])
    · have he' : isExpChar (numRd c q) = false := by simpa using he
      rw [he']
      simp only [Bool.not_false, ite_true]
      rw [hctx.none_of (an_fail_fast c hwf p hp (hM.2.1 hTf he'))]
      exact an_fail_at hctx (by an_keeps hk) (by simp [Stage2Labels.fail])
  · rw [ht]
    wp_step
    have hT : isTerminator (numRd c q) = true := by simp [isTerminator, ht]
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    refine an_stp_push base c entry σ d _ 0x3b4#64 20#5 15#5 (.int z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x3b4)
      (by regs_simp [h20]) (by regs_simp [hw]) ?_
    · an_keeps hk
    · intro t htpc htinv _
      have hrt : t.status = .Running := by have := htinv.running; simpa using this
      refine step_b (by simp only [htpc, BitVec.reduceAdd]) hrt (stage2_fetch base an_decode_0x3b8) ?_
      refine an_after_cont base c entry σ _ _ r p (.int z) hwf hctx.cls ?_
        (by simp [Stage2Labels.array_continue]) ?_ hctx.res hctx.cont
      · exact an_except_setPC _ htinv
      · rcases hN with ⟨h, _, _⟩ | ⟨h, hk'⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, hk'⟩

end SimdJson.Stage2
