import SimdJson.Proofs.ObjNum.Goals

/-!
# Numbers in objects: the integer tail (`50:` at `0xddc`)

`cmp x11, #0; cneg x15, x14, ne`, then by the byte `w13` after the digits: `,` → the two tape
words and `OBJ_COMMA_KEY`; `}` → the words, `add x2, x2, #4; b .Lobj_close`; another
terminator → the words, `b .Lobject_continue`; `e`/`E` → `mov x13, #0; b 6f`; else `.Lfail`.
This is `fastIntTail`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp fastIntTail FastScan Mant
  isTerminator isExpChar)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem on_tag_int (i : Int) : (numberWords (.int i)).1.toBitVec = 0x6c00000000000000#64 := rfl

/-- `orr w, b, #0x20; cmp w, #'e'` recognises `e` and `E`. -/
theorem on_exp_char (b : UInt8) :
    isExpChar b = true ↔ (BitVec.zeroExtend 32 b.toBitVec ||| 32#32) = 101#32 := by
  simp only [isExpChar, Bool.or_eq_true, NumMant.beq_toBitVec, decide_eq_true_eq]
  generalize b.toBitVec = x
  constructor
  · intro h; rcases h with h | h <;> subst h <;> decide
  · intro h; bv_decide

theorem on_exp_char' (b : UInt8) :
    isExpChar b = true ↔ BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 b.toNat)) ||| 137438953504#64) = 101#32 := by
  have e : BitVec.ofNat 64 b.toNat = b.toBitVec.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]
  simp only [isExpChar, Bool.or_eq_true, NumMant.beq_toBitVec, decide_eq_true_eq]
  generalize b.toBitVec = x
  constructor
  · intro h; rcases h with h | h <;> subst h <;> decide
  · intro h; bv_decide

/-- A terminator byte's table entry is `0` or `1`. -/
theorem on_term01 (n : Nat) : Stage2Tables.terminator n = 0 ∨ Stage2Tables.terminator n = 1 := by
  unfold Stage2Tables.terminator; split <;> simp

theorem on_int_word (b : Bool) (v : Nat) (hv : v < 2 ^ 63) :
    (if ((if b then 1#64 else 0#64) == 0#64) = true then BitVec.ofNat 64 v
      else -BitVec.ofNat 64 v) =
      (numberWords (.int (if b then -(v : Int) else v))).2.toBitVec := by
  cases b
  · simp [numberWords]
    apply BitVec.eq_of_toNat_eq; simp [UInt64.ofInt]; omega
  · simp [numberWords]
    apply BitVec.eq_of_toNat_eq; simp [UInt64.ofInt, BitVec.toNat_neg]; omega

/-- What the fast parser emits for an integer followed by a terminator. -/
theorem on_int_emit (c : Call) (p v q : Nat)
    (hscan : fastScan (numRd c) p = fastIntTail (numRd c) v q)
    (ht : isTerminator (numRd c q) = true) :
    fastNumber (inputOf c.input) (numRd c) p =
      .emit (.int (if (numRd c p == 0x2d) = true then -(v : Int) else v)) q := by
  simp only [fastNumber, hscan, fastIntTail, ht, if_true]

set_option maxHeartbeats 2000000 in
/-- **The integer tail.** -/
theorem on_int_tail (hSlow : StringSlowStatement) {base : BitVec 64} {c : Call} {entry : State}
    {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State}
    {v q : Nat} (hS : OnSetup base c entry p σ r) (hexp : OnExp base c entry p σ r d)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hpc : s.pc = base + 0xddc#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hm : fastMant (numRd c) p = .int v q)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 v) (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx13 : s.readReg64 .x13 = (numRd c q).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 q) :
    Run base c entry r s (LiveMemory base c entry d) := by
  obtain ⟨hv18, hq19⟩ := on_mant_int (numRd c) p v q hm
  have hscan : fastScan (numRd c) p = fastIntTail (numRd c) v q := on_scan_mant c p hm
  have f0 := stage2_fetch base onum_decode_0xddc
  have f1 := stage2_fetch base onum_decode_0xde0
  have f2 := stage2_fetch base onum_decode_0xde4
  have f3 := stage2_fetch base onum_decode_0xde8
  unfold Run
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hneg : negBit (numRd c) p = if (numRd c p == 0x2d) = true then 1#64 else 0#64 := rfl
  have h63 : v < 2 ^ 63 := Nat.lt_of_lt_of_le hv18 (by decide)
  rw [hneg, on_int_word _ v h63]
  have hkeep : ∀ t : State, t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
        t.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, t.readVReg128 i = s.readVReg128 i) →
      InvExceptPC base c entry .objCont σ d t :=
    fun t h1 h2 h3 h4 => on_keep (Or.inr (Or.inl rfl)) hinv h1 h2 h3 (fun i _ => h4 i)
  have hx20 : s.readReg64 .x20 = 0x6c00000000000000#64 := by
    have := hinv.x20; simpa [InvExceptPC] using this
  have hx25 : s.readReg64 .x25 = c.tables + 256#64 := by
    have := hinv.x25; simpa [InvExceptPC] using this
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hβ : numRd c q = β at hx13 ⊢
  by_cases hc : β = 0x2c
  · -- `,`
    have hc1 : ¬ ((BitVec.zeroExtend 32 β.toBitVec != 44#32) = true) := by subst hc; decide
    rw [if_neg hc1]
    have hf := on_int_emit c p v q hscan (by rw [hβ, hc]; decide)
    refine on_stp_push base c entry σ d _ 0xdec#64 20#5 15#5
      (.int (if (numRd c p == 0x2d) = true then -(v : Int) else v)) hS.wf ?_ hS.room (by simp)
      (by simp [hrun]) (stage2_fetch base onum_decode_0xdec) ?_ (by regs_simp []) ?_
    · refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i => by simp)
      have : r ≠ .x15 := by intro h; subst h; simp at hr
      simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
    · rw [on_tag_int]; regs_simp [hx20]
    · intro t ht hinvt _
      exact on_fin_comma hS hf (by rw [hβ, hc]) (on_comma_int hSlow base c entry _ _ hS.wf) hinvt
        (by rw [ht]; rfl)
  · have hc1 : (BitVec.zeroExtend 32 β.toBitVec != 44#32) = true := by
      have : β.toBitVec ≠ 0x2c#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
      simp only [bne_iff_ne, ne_eq]; intro h; apply this; bv_decide
    rw [if_pos hc1]
    have f4 := stage2_fetch base onum_decode_0xe90
    have f5 := stage2_fetch base onum_decode_0xe94
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hkeep1 : ∀ t : State, t.status = .Running → t.sp = s.sp →
        (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
          t.readReg64 r = s.readReg64 r) →
        (∀ i : BitVec 5, t.readVReg128 i = s.readVReg128 i) →
        InvExceptPC base c entry .objCont σ d t := hkeep
    by_cases hc' : β = 0x7d
    · -- `}`
      have hc2 : ¬ ((BitVec.zeroExtend 32 β.toBitVec != 125#32) = true) := by subst hc'; decide
      rw [if_neg hc2]
      have hf := on_int_emit c p v q hscan (by rw [hβ, hc']; decide)
      refine on_stp_push base c entry σ d _ 0xe98#64 20#5 15#5
        (.int (if (numRd c p == 0x2d) = true then -(v : Int) else v)) hS.wf ?_ hS.room (by simp)
        (by simp [hrun]) (stage2_fetch base onum_decode_0xe98) ?_ (by regs_simp []) ?_
      · refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i => by simp)
        have : r ≠ .x15 := by intro h; subst h; simp at hr
        simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
      · rw [on_tag_int]; regs_simp [hx20]
      · intro t ht hinvt _
        exact on_fin_close hS hf (by rw [hβ, hc']) hinvt (k := 0xe9c#64) (by rw [ht]; rfl)
          (stage2_fetch base onum_decode_0xe9c) (stage2_fetch base onum_decode_0xea0) (by bv_omega)
    · have hc2 : (BitVec.zeroExtend 32 β.toBitVec != 125#32) = true := by
        have : β.toBitVec ≠ 0x7d#8 := fun h => hc' (UInt8.toBitVec_inj.mp h)
        simp only [bne_iff_ne, ne_eq]; intro h; apply this; bv_decide
      rw [if_pos hc2]
      have hβ64 : β.toBitVec.zeroExtend 64 = BitVec.ofNat 64 β.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      refine step_ldrb_reg (by simp) (by simp [hrun]) (stage2_fetch base onum_decode_0xea4)
        (by regs_simp [hx25]) (by regs_simp [hx13, hβ64]) (load_term base c entry d β.toNat (UInt8.toNat_lt β))
        rfl ?_
      have f6 := stage2_fetch base onum_decode_0xea8
      wp_step
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hterm : isTerminator β = (Stage2Tables.terminator β.toNat == 1) := rfl
      rcases on_term01 β.toNat with ht | ht
      · rw [ht]
        have hne : (BitVec.zeroExtend 64 (BitVec.ofNat 8 0) == 0#64) = true := by decide
        rw [if_pos hne]
        have hnt : isTerminator β = false := by rw [hterm, ht]; rfl
        have f7 := stage2_fetch base onum_decode_0xeb4
        have f8 := stage2_fetch base onum_decode_0xeb8
        have f9 := stage2_fetch base onum_decode_0xebc
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        wp_step
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        by_cases he : isExpChar β = true
        · have hc3 : ¬ ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.ofNat 64 β.toNat)) ||| 137438953504#64) != 101#32) = true) := by
            rw [(on_exp_char' β).mp he]; decide
          rw [if_neg hc3]
          have f10 := stage2_fetch base onum_decode_0xec0
          have f11 := stage2_fetch base onum_decode_0xec4
          wp_step
          try simp only [BitVec.add_assoc, BitVec.reduceAdd]
          wp_step
          try simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hsc : fastScan (numRd c) p = fastExp (numRd c) v 0 q := by
            rw [hscan]; simp only [fastIntTail, hβ, hnt, he]; rfl
          refine hexp _ v 0 q (by simp) (by simp [hrun]) ?_ (by regs_simp [hx9]) (by regs_simp [hx11])
            (by regs_simp [hx12]) (by omega) (by regs_simp [hx14]) (by regs_simp [])
            (by decide) (by decide) hsc
          refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i => by simp)
          have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
          have h10 : r ≠ .x10 := by intro h; subst h; simp at hr
          have h13 : r ≠ .x13 := by intro h; subst h; simp at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15,
            Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10,
            Arm64.State.readReg64_writeReg64_ne _ _ _ _ h13]
        · have hc3 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              (BitVec.ofNat 64 β.toNat)) ||| 137438953504#64) != 101#32) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; exact he ((on_exp_char' β).mpr h)
          rw [if_pos hc3]
          have hsc : fastScan (numRd c) p = .fail := by
            rw [hscan]; simp only [fastIntTail, hβ, hnt, Bool.false_eq_true, if_false]
            simp only [Bool.not_eq_true] at he; rw [he]; rfl
          rw [on_fail_r hS hsc]
          refine on_fail (cont := .objCont) (σ := σ) ?_ (by simp) (by simp [hrun])
          refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i => by simp)
          have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
          have h10 : r ≠ .x10 := by intro h; subst h; simp at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15,
            Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10]
      · rw [ht]
        have hne : ¬ ((BitVec.zeroExtend 64 (BitVec.ofNat 8 1) == 0#64) = true) := by decide
        rw [if_neg hne]
        have hf := on_int_emit c p v q hscan (by rw [hβ, hterm, ht]; rfl)
        refine on_stp_push base c entry σ d _ 0xeac#64 20#5 15#5
          (.int (if (numRd c p == 0x2d) = true then -(v : Int) else v)) hS.wf ?_ hS.room (by simp)
          (by simp [hrun]) (stage2_fetch base onum_decode_0xeac) ?_ (by regs_simp []) ?_
        · refine hkeep _ (by simp [hrun]) (by simp) (fun r hr => ?_) (fun i => by simp)
          have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
          have h10 : r ≠ .x10 := by intro h; subst h; simp at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15,
            Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10]
        · rw [on_tag_int]; regs_simp [hx20]
        · intro t ht' hinvt _
          exact on_fin_cont hS hf hinvt (k := 0xeb0#64) (by rw [ht']; rfl)
            (stage2_fetch base onum_decode_0xeb0) (by bv_omega)


end SimdJson.Stage2
