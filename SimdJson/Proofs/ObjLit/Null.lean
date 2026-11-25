import SimdJson.Proofs.ObjLit.Store

/-! # Stage 2 objects: `.Lo_null` -/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- `OBJ_COMMA_KEY` of `null` (at `0x1610`). -/
theorem ol_null_comma (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ₁ : S) (d : Data) (hwf : c.WellFormed) :
    OlCommaKey base c entry σ₁ d (0x1608#64 + 8#64) := by
  intro s r hpc hinv hc hres hcont
  have hc0 := stage2_fetch base olit_decode_0x1610
  have hc1 := stage2_fetch base olit_decode_0x1614
  have hc2 := stage2_fetch base olit_decode_0x1618
  have hc3 := stage2_fetch base olit_decode_0x161c
  have hc4 := stage2_fetch base olit_decode_0x1620
  have hc5 := stage2_fetch base olit_decode_0x1624
  have hf0 := stage2_fetch base olit_decode_0x1628
  have hf1 := stage2_fetch base olit_decode_0x162c
  have hf2 := stage2_fetch base olit_decode_0x1630
  have hf3 := stage2_fetch base olit_decode_0x1634
  have hf4 := stage2_fetch base olit_decode_0x1638
  have hf5 := stage2_fetch base olit_decode_0x163c
  have hf6 := stage2_fetch base olit_decode_0x1640
  have hg0 := stage2_fetch base olit_decode_0x1644
  have hg1 := stage2_fetch base olit_decode_0x1648
  have hg2 := stage2_fetch base olit_decode_0x164c
  have hg3 := stage2_fetch base olit_decode_0x1650
  have hg4 := stage2_fetch base olit_decode_0x1654
  have hg5 := stage2_fetch base olit_decode_0x1658
  have hg6 := stage2_fetch base olit_decode_0x165c
  have hg7 := stage2_fetch base olit_decode_0x1660
  have hg8 := stage2_fetch base olit_decode_0x1664
  have hg9 := stage2_fetch base olit_decode_0x1668
  have hg10 := stage2_fetch base olit_decode_0x166c
  have hg11 := stage2_fetch base olit_decode_0x1670
  have hg12 := stage2_fetch base olit_decode_0x1674
  have hg13 := stage2_fetch base olit_decode_0x1678
  have hg14 := stage2_fetch base olit_decode_0x167c
  have hg15 := stage2_fetch base olit_decode_0x1680
  have ht0 := stage2_fetch base olit_decode_0x1684
  have ht1 := stage2_fetch base olit_decode_0x1688
  have ht2 := stage2_fetch base olit_decode_0x168c
  have ht3 := stage2_fetch base olit_decode_0x1690
  have ht4 := stage2_fetch base olit_decode_0x1694
  have ht5 := stage2_fetch base olit_decode_0x1698
  have ht6 := stage2_fetch base olit_decode_0x169c
  have ht7 := stage2_fetch base olit_decode_0x16a0
  have ht8 := stage2_fetch base olit_decode_0x16a4
  have ht9 := stage2_fetch base olit_decode_0x16a8
  have ht10 := stage2_fetch base olit_decode_0x16ac
  have hs0 := stage2_fetch base olit_decode_0x16bc
  have hs1 := stage2_fetch base olit_decode_0x16c0
  exact obj_comma_key_spec hSlow base c entry σ₁ d s r 0x1610#64 0x1628#64 0x16bc#64 0x1684#64
    _ _ _ _ _ _ _ hwf hpc hc0 hc1 hc2 hc3 hc4 hc5 (by bv_omega) (by decide)
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    hg10 hg11 hg12 hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
    (by bv_omega) (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega)
    (by bv_omega) hinv hc hres hcont

set_option maxHeartbeats 1000000 in
/-- `.Lo_null`. -/
theorem ol_null (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call) (entry : State)
    (p0 : Nat) (σ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p0 = 5)
    (hinv : Inv base c entry (.objValue p0) σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.objValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.objValue p0) σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hp0 : (inputOf c.input).idx.getD (σ.k - 1) 0 = p0 := hok.value_at p0 (Or.inr rfl)
  have hp0lt : p0 < c.input.size := by
    rw [← hp0, idx_getD_eq c (by omega)]; exact (index_facts c.input).2 _ _
  have hpc : s.pc = base + 0x15e4#64 := by
    rw [hinv.pc]; simp only [ctlPC, objHandler]; rw [hcls]; rfl
  have h9 := (hinv.x9 p0 (Or.inr rfl)).1
  have h0 := hinv.x0
  have h4 := hinv.x4
  have hrun := hinv.running
  have hf0 := stage2_fetch base olit_decode_0x15e4
  have hf1 := stage2_fetch base olit_decode_0x15e8
  have hf2 := stage2_fetch base olit_decode_0x15ec
  have hf3 := stage2_fetch base olit_decode_0x15f0
  have hf4 := stage2_fetch base olit_decode_0x15f4
  have hf5 := stage2_fetch base olit_decode_0x15f8
  have hf6 := stage2_fetch base olit_decode_0x15fc
  have hf7 := stage2_fetch base olit_decode_0x1600
  have hf8 := stage2_fetch base olit_decode_0x1604
  have hload := load_input64 base c entry d p0 hwf (by omega)
  generalize hb0 : padByte c p0 = b0 at hload
  generalize hb1 : padByte c (p0 + 1) = b1 at hload
  generalize hb2 : padByte c (p0 + 2) = b2 at hload
  generalize hb3 : padByte c (p0 + 3) = b3 at hload
  generalize hb4 : padByte c (p0 + 4) = b4 at hload
  generalize hb5 : padByte c (p0 + 5) = b5 at hload
  generalize hb6 : padByte c (p0 + 6) = b6 at hload
  generalize hb7 : padByte c (p0 + 7) = b7 at hload
  rw [live_tape1_split base c entry d σ.tape.size hm] at hload ⊢
  rw [← BitVec.add_zero (c.buf + BitVec.ofNat 64 p0)] at hload
  unfold Run
  wp_step
  refine step_ldr64_off (k := 5608#64) (by simp) (by simp [hrun]) hf1 (by regs_simp []) hload rfl ?_
  sym_block
  wp_step
  have hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) =
      some (Tape.tagNull, [0x6e, 0x75, 0x6c, 0x6c]) := by
    rw [hcls]; rfl
  have hsp := hinv.sp
  have h18 := hinv.x18
  by_cases hmt : (BitVec.truncate 32 (pack64 b0 b1 b2 b3 b4 b5 b6 b7) != 1819047278#32) = true
  · rw [if_pos hmt]
    have hne : b0 ≠ 0x6e#8 ∨ b1 ≠ 0x75#8 ∨ b2 ≠ 0x6c#8 ∨ b3 ≠ 0x6c#8 := by
      simp only [pack64] at hmt; bv_decide
    have hr : r = none := by
      rcases hne with h | h | h | h
      · exact ol_lit_mismatch_fail c σ p0 _ _ r hlitof 0 (by decide) (by rw [Nat.add_zero, hb0]; exact h) hres
      · exact ol_lit_mismatch_fail c σ p0 _ _ r hlitof 1 (by decide) (by rw [hb1]; exact h) hres
      · exact ol_lit_mismatch_fail c σ p0 _ _ r hlitof 2 (by decide) (by rw [hb2]; exact h) hres
      · exact ol_lit_mismatch_fail c σ p0 _ _ r hlitof 3 (by decide) (by rw [hb3]; exact h) hres
    subst hr
    rw [← live_tape1_split base c entry d σ.tape.size hm]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) hinv.sp_aligned
      (by simp [h18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized
  · rw [if_neg hmt]
    wp_step
    wp_step
    wp_step
    have hw : (Tape.word Tape.tagNull 0).toBitVec = 7926335344172072960#64 := by decide
    rw [← hw, live_tape1_join base c entry d σ.tape.size hm]
    have hmm : b0 = 0x6e#8 ∧ b1 = 0x75#8 ∧ b2 = 0x6c#8 ∧ b3 = 0x6c#8 := by
      simp only [pack64, bne_iff_ne, ne_eq, Decidable.not_not] at hmt; bv_decide
    have hf9 := stage2_fetch base olit_decode_0x1608
    have hf10 := stage2_fetch base olit_decode_0x160c
    have hf11 := stage2_fetch base olit_decode_0x16b0
    have hf12 := stage2_fetch base olit_decode_0x16b4
    have hf13 := stage2_fetch base olit_decode_0x16b8
    refine ol_after_store base c entry σ d s _ r 0x1608#64 _ _ p0 Tape.tagNull
      [0x6e, 0x75, 0x6c, 0x6c] hwf hinv hlitof (by decide) (by decide) ?_ (by simp) (by simp [hrun])
      (by simp) ?_ (fun i => by simp) (by regs_simp [h4]; exact tape_next _ _) ?_ hf9 hf10
      (ol_null_comma hSlow base c entry _ _ hwf) hf11 hf12 hf13 (by bv_omega) (by bv_omega)
      hres hcont
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with
        rfl | rfl | rfl | rfl
      · simp [hb0, hmm.1]
      · simp [hb1, hmm.2.1]
      · simp [hb2, hmm.2.2.1]
      · simp [hb3, hmm.2.2.2]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a4, a9, a10, a11, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
        Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
    · regs_simp []
      rw [show p0 + ([0x6e, 0x75, 0x6c, 0x6c] : List UInt8).length = p0 + 4 from rfl, hb4]
      simp only [pack64]
      bv_decide

end SimdJson.Stage2
