import SimdJson.Proofs.ArrNum.IntTail
import SimdJson.Proofs.Stage2Clinger
import SimdJson.Proofs.NumRoutines.ElFacts

/-!
# The array number handler: the short fraction tail (`0x448`)

By the byte after the fraction digits: `,` / `]` / a terminator → `ucvtf d0, x14;
fdiv d0, d0, d1; fmov x14, d0; orr x14, x14, x11, lsl #63; stp x26, x14, [x4], #16` (Clinger's
exact division, `clinger`) and the three continuations; `e`/`E` → `neg x13, x13; b 6f`; else
`.Lfail`. This is `fastFracTail … false`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastFracTail fastMant isTerminator isExpChar
  fastScan_eq_mant Mant signBit clingerBits)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem an_binary64Bits_lt (a b bits : Nat) (h : binary64Bits a b = some bits) :
    bits < 2 ^ 63 := by
  unfold binary64Bits at h
  simp only at h
  split at h
  · injection h with h; omega
  · cases h

theorem an_clinger_lt (sig f : Nat) : clingerBits sig f < 2 ^ 63 := by
  unfold clingerBits SimdJson.Model.Stage2.nearestBits decimalToBinary64
  by_cases h0 : sig = 0
  · simp [h0]
  · have h0' : (sig == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ite_false]
    generalize hb : binary64Bits (sig * 10 ^ (-(f : Int)).toNat) (10 ^ (-(-(f : Int))).toNat) = o
    cases o with
    | none => simp
    | some bits =>
      have := an_binary64Bits_lt _ _ _ hb
      simp
      omega

/-- The double the short fraction path writes, with its sign. -/
theorem an_clinger_word (c : Call) (p sig fl : Nat) (hs : sig < 10 ^ 14) (h1 : 1 ≤ fl)
    (h2 : fl ≤ 13) :
    (fpDiv64 (evalIntToFp64_64 true (BitVec.ofNat 64 sig))
        (BitVec.ofNat 64 (Stage2Tables.pow10Double fl)) ||| negBit (numRd c) p <<< 63) =
      (numberWords (.double (UInt64.ofNat (signBit (numRd c p == 0x2d) +
        clingerBits sig fl)))).2.toBitVec := by
  have hW := clinger sig fl hs h1 h2
  have e : evalIntToFp64_64 true (BitVec.ofNat 64 sig) = evalFixedToFp64_64 true 0 (BitVec.ofNat 64 sig) := rfl
  rw [e]
  have hlt : (fpDiv64 (evalFixedToFp64_64 true 0 (BitVec.ofNat 64 sig))
      (BitVec.ofNat 64 (Stage2Tables.pow10Double fl))).toNat < 2 ^ 63 := by
    rw [hW]; exact an_clinger_lt sig fl
  have := sign_or (numRd c p == 0x2d) _ hlt
  rw [hW] at this
  simp only [numberWords]
  rw [← this]
  rfl

theorem an_neg_ofNat (n : Nat) : -(BitVec.ofNat 64 n) = BitVec.ofInt 64 (-(n : Int)) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]

/-- The model on a short fraction mantissa. -/
theorem an_fracS_model (c : Call) (p sig fl q : Nat) (hm : fastMant (numRd c) p = .frac false sig fl q) :
    (isTerminator (numRd c q) = true → fastNumber (inputOf c.input) (numRd c) p =
      .emit (.double (UInt64.ofNat (signBit (numRd c p == 0x2d) + clingerBits sig fl))) q) ∧
    (isTerminator (numRd c q) = false → isExpChar (numRd c q) = false →
      fastNumber (inputOf c.input) (numRd c) p = .fail) ∧
    (isExpChar (numRd c q) = true →
      fastScan (numRd c) p = SimdJson.Model.Stage2.fastExp (numRd c) sig (-(fl : Int)) q) := by
  have hs : fastScan (numRd c) p = fastFracTail (numRd c) false sig fl q := by
    rw [fastScan_eq_mant, hm]; rfl
  refine ⟨fun ht => ?_, fun ht he => ?_, fun he => ?_⟩
  · unfold fastNumber; rw [hs]; simp [fastFracTail, ht]
  · unfold fastNumber; rw [hs]; simp [fastFracTail, ht, he]
  · rw [hs]
    have ht : isTerminator (numRd c q) = false := by
      have h2 : numRd c q = 0x65 ∨ numRd c q = 0x45 := by
        simpa [isExpChar] using he
      rcases h2 with h2 | h2 <;> rw [h2] <;> decide
    simp [fastFracTail, ht, he]

theorem AnKeeps.vwrite {s₀ t : State} (h : AnKeeps s₀ t) (i : BitVec 5) (v : BitVec 128)
    (hi : i.toNat < 8) : AnKeeps s₀ (t.writeVReg128 i v) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun r hr => by
    simp [ProofLib.State.readReg64_writeVReg128, h.2.2.1 r hr], fun j hj => ?_⟩
  rw [ProofLib.State.readVReg128_writeVReg128]
  have : j ≠ i := by intro e; subst e; omega
  rw [if_neg this]; exact h.2.2.2 j hj

theorem AnKeeps.fpsr {s₀ t : State} (h : AnKeeps s₀ t) (f : BitVec 32) :
    AnKeeps s₀ (t.orFpsr f) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by
    simp [Arm64.State.readReg64_orFpsr, h.2.2.1 r hr],
    fun j hj => by simp [Arm64.State.readVReg128_orFpsr, h.2.2.2 j hj]⟩

/-- `AnKeeps s₀ t` through scratch writes, `v0` writes and FPSR updates. -/
macro "an_keeps' " h:term : tactic =>
  `(tactic| (repeat (first | with_reducible exact $h | with_reducible refine AnKeeps.pc ?_ _ |
    with_reducible refine AnKeeps.pstate ?_ _ |
    with_reducible refine AnKeeps.write ?_ _ _ (by simp) |
    with_reducible refine AnKeeps.fpsr ?_ _ |
    with_reducible refine AnKeeps.vwrite ?_ _ _ (by decide))))

theorem an_short_tail (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig fl q : Nat)
    (hpc : s.pc = base + 0x448#64) (hk : AnKeeps s₀ s)
    (hm : fastMant (numRd c) p = .frac false sig fl q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 fl)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q)
    (hx10 : s.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64)
    (hv1 : s.readVReg128 1#5 = (BitVec.ofNat 64 (Stage2Tables.pow10Double fl)).zeroExtend 128)
    (hexp : isExpChar (numRd c q) = true → ∀ s' : State, s'.pc = base + 0x6dc#64 →
      AnKeeps s₀ s' → s'.readReg64 .x14 = BitVec.ofNat 64 sig →
      s'.readReg64 .x13 = BitVec.ofInt 64 (-(fl : Int)) →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x11 = negBit (numRd c) p →
      Run base c entry r s' (LiveMemory base c entry d)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hp := hctx.p_lt
  have hrun := hk.1
  have hinv0 := hctx.inv
  have hk1 := hinv0.ok.k_pos
  have hkn := hinv0.ok.k_le
  have hval := hinv0.ok.value_at p (Or.inl rfl)
  have hwf := hctx.wf
  have hB := an_mant_fracS _ _ _ _ _ hm
  have hword := an_clinger_word c p sig fl hB.1 hB.2.1 hB.2.2.1
  have hM := an_fracS_model c p sig fl q hm
  generalize hz : UInt64.ofNat (signBit (numRd c p == 0x2d) + clingerBits sig fl) = z at hword hM
  have h26 : s.readReg64 .x26 = (numberWords (.double z)).1.toBitVec :=
    (hk.2.2.1 .x26 (by simp)).trans (hinv0.x26.trans rfl)
  have h25 : s.readReg64 .x25 = c.tables + 256#64 := (hk.2.2.1 .x25 (by simp)).trans hinv0.x25
  have hf0 := stage2_fetch base an_decode_0x448
  have hf1 := stage2_fetch base an_decode_0x44c
  unfold Run
  wp_step
  wp_step
  by_cases hc : numRd c q = 0x2c
  · -- `,`
    rw [if_neg (by rw [hc]; decide)]
    have hT : isTerminator (numRd c q) = true := by rw [hc]; exact an_term_comma
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    have hf2 := stage2_fetch base an_decode_0x450
    have hf3 := stage2_fetch base an_decode_0x454
    have hf4 := stage2_fetch base an_decode_0x458
    have hf5 := stage2_fetch base an_decode_0x45c
    wp_step
    wp_step
    wp_step
    wp_step
    refine an_stp_push base c entry σ d _ 0x460#64 26#5 14#5 (.double z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x460)
      (by regs_simp [h26, ProofLib.State.readReg64_writeVReg128, Arm64.State.readReg64_orFpsr])
      (by regs_simp [hword, ProofLib.State.readReg64_writeVReg128,
        Arm64.State.readReg64_orFpsr]) ?_
    · an_keeps' hk
    · intro t htpc htinv _
      exact an_after_comma base c entry σ _ t r 0x464#64 p (.double z) q hwf hctx.cls
        (by simp only [htpc, BitVec.reduceAdd]) (by simpa using stage2_fetch base an_decode_0x464)
        (by simpa using stage2_fetch base an_decode_0x468)
        (by simpa using stage2_fetch base an_decode_0x46c)
        (by simpa using stage2_fetch base an_decode_0x470)
        (by simpa using stage2_fetch base an_decode_0x474)
        (by simpa using stage2_fetch base an_decode_0x478)
        (by simpa using stage2_fetch base an_decode_0x47c) htinv hN hc hctx.res hctx.cont
  rw [if_pos (an_bne32 _ 44 (an_ne_toNat hc) (by decide))]
  have hf6 := stage2_fetch base an_decode_0x480
  have hf7 := stage2_fetch base an_decode_0x484
  wp_step
  wp_step
  by_cases hd : numRd c q = 0x5d
  · -- `]`
    rw [if_neg (by rw [hd]; decide)]
    have hT : isTerminator (numRd c q) = true := by rw [hd]; exact an_term_close
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    have hf2 := stage2_fetch base an_decode_0x488
    have hf3 := stage2_fetch base an_decode_0x48c
    have hf4 := stage2_fetch base an_decode_0x490
    have hf5 := stage2_fetch base an_decode_0x494
    wp_step
    wp_step
    wp_step
    wp_step
    refine an_stp_push base c entry σ d _ 0x498#64 26#5 14#5 (.double z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x498)
      (by regs_simp [h26, ProofLib.State.readReg64_writeVReg128, Arm64.State.readReg64_orFpsr])
      (by regs_simp [hword, ProofLib.State.readReg64_writeVReg128,
        Arm64.State.readReg64_orFpsr]) ?_
    · an_keeps' hk
    · intro t htpc htinv _
      exact an_after_close base c entry σ _ t r 0x49c#64 _ p (.double z) q hwf hctx.cls
        (by simp only [htpc, BitVec.reduceAdd]) (by simpa using stage2_fetch base an_decode_0x49c)
        (by simpa using stage2_fetch base an_decode_0x4a0) (by simp [Stage2Labels.arr_close])
        htinv hN hd hctx.res hctx.cont
  rw [if_pos (an_bne32 _ 93 (an_ne_toNat hd) (by decide))]
  have hf8 := stage2_fetch base an_decode_0x4a4
  have hf9 := stage2_fetch base an_decode_0x4a8
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf8 (by regs_simp [h25])
    (by regs_simp [hx10]; apply BitVec.eq_of_toNat_eq; simp)
    (load_term base c entry d (numRd c q).toNat (UInt8.toNat_lt _)) rfl ?_
  have ht01 : Stage2Tables.terminator (numRd c q).toNat = 0 ∨
      Stage2Tables.terminator (numRd c q).toNat = 1 := by
    unfold Stage2Tables.terminator; split <;> simp
  rcases ht01 with ht | ht
  · rw [ht]
    wp_step
    have hTf : isTerminator (numRd c q) = false := by simp [isTerminator, ht]
    have hf10 := stage2_fetch base an_decode_0x4c4
    have hf11 := stage2_fetch base an_decode_0x4c8
    have hf12 := stage2_fetch base an_decode_0x4cc
    wp_step
    wp_step
    wp_step
    rw [an_exp_cond]
    by_cases he : isExpChar (numRd c q) = true
    · rw [he]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hf13 := stage2_fetch base an_decode_0x4d0
      have hf14 := stage2_fetch base an_decode_0x4d4
      wp_step
      refine step_b (by simp) (by simp [hrun]) hf14 ?_
      exact hexp he _ (by simp) (by an_keeps hk) (by regs_simp [hx14])
        (by regs_simp [hx13, an_neg_ofNat]) (by regs_simp [hx12]) (by regs_simp [hx11])
    · have he' : isExpChar (numRd c q) = false := by simpa using he
      rw [he']
      simp only [Bool.not_false, ite_true]
      rw [hctx.none_of (an_fail_fast c hwf p hp (hM.2.1 hTf he'))]
      exact an_fail_at hctx (by an_keeps hk) (by simp [Stage2Labels.fail])
  · rw [ht]
    wp_step
    have hT : isTerminator (numRd c q) = true := by simp [isTerminator, ht]
    obtain ⟨hN, _⟩ := an_next_emit c hwf σ p _ q hk1 hkn hval hp (hM.1 hT)
    have hf2 := stage2_fetch base an_decode_0x4ac
    have hf3 := stage2_fetch base an_decode_0x4b0
    have hf4 := stage2_fetch base an_decode_0x4b4
    have hf5 := stage2_fetch base an_decode_0x4b8
    wp_step
    wp_step
    wp_step
    wp_step
    refine an_stp_push base c entry σ d _ 0x4bc#64 26#5 14#5 (.double z) hwf (an_inv_cont hctx ?_)
      hctx.room (by simp) (by simp [hrun]) (by simpa using stage2_fetch base an_decode_0x4bc)
      (by regs_simp [h26, ProofLib.State.readReg64_writeVReg128, Arm64.State.readReg64_orFpsr])
      (by regs_simp [hword, ProofLib.State.readReg64_writeVReg128,
        Arm64.State.readReg64_orFpsr]) ?_
    · an_keeps' hk
    · intro t htpc htinv _
      have hrt : t.status = .Running := by have := htinv.running; simpa using this
      refine step_b (by simp only [htpc, BitVec.reduceAdd]) hrt (stage2_fetch base an_decode_0x4c0) ?_
      refine an_after_cont base c entry σ _ _ r p (.double z) hwf hctx.cls (an_except_setPC _ htinv)
        (by simp [Stage2Labels.array_continue]) ?_ hctx.res hctx.cont
      rcases hN with ⟨h, _, _⟩ | ⟨h, hk'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hk'⟩

end SimdJson.Stage2
