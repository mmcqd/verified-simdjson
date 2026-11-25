import SimdJson.Proofs.ObjNum.Comma

/-!
# Numbers in objects: the number's two tape words

`on_stp_push`: `stp xA, xB, [x4], #16` of the two words of `numberWords dn` gives
`InvExceptPC … .objCont (pushNumber σ dn)` (after `an_stp_push` of the array handler).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue isStructural)
open SimdJson.Proofs.Stage2Prog

/-- **The two tape words of a number**: `stp xA, xB, [x4], #16`. -/
theorem on_stp_push {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State) (k : BitVec 64)
    (ra rb : BitVec 5) (dn : DomNumber) (hwf : c.WellFormed)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf : (machineCode base).fetch (base + k) =
      some (.stp .W64 (.gpr ra) (.gpr rb) (.PostIndex (.gpr 4#5) 16#64)))
    (ha : s.readReg64 (.gpr ra) = (numberWords dn).1.toBitVec)
    (hb : s.readReg64 (.gpr rb) = (numberWords dn).2.toBitVec)
    (hnext : ∀ t : State, t.pc = base + (k + 4#64) →
      InvExceptPC base c entry .objCont (pushNumber σ dn)
        (pushData d σ.tape.size (numberWords dn).1.toBitVec (numberWords dn).2.toBitVec) t →
      (∀ r : Reg, r ≠ .x4 → t.readReg64 r = s.readReg64 r) →
      SepWP (machineCode base) (returnAddress entry) t
        (LiveMemory base c entry
          (pushData d σ.tape.size (numberWords dn).1.toBitVec (numberWords dn).2.toBitVec)) post) :
    SepWP (machineCode base) (returnAddress entry) s (LiveMemory base c entry d) post := by
  have hcap := hwf.tape_has_room
  have hkn : σ.k ≤ c.indices.size := hinv.ok.k_le
  have hm : σ.tape.size + 1 < c.tapeCap := by omega
  have h4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hinv.x4; simpa using this
  rw [live_tape2_split base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hm]
  have ha1 : c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) =
      c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  refine nt_step_stp64_post hpc hrun hf h4 ha hb (SepStore64.left (SepStore64.here rfl))
    (SepStore64.right (SepStore64.left (SepStore64.here ha1))) rfl ?_
  intro mem
  rw [live_tape2_join base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hm]
  have hregs : ∀ r : Reg, r ≠ .x4 →
      (((s.writeReg64 (.gpr 4#5) (c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 16#64)).setPC
        (base + (k + 4#64))).setMem mem).readReg64 r = s.readReg64 r := by
    intro r hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC]
    exact Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr
  refine hnext _ (by simp) ?_ hregs
  refine inv_push dn (Or.inr (Or.inl rfl)) hinv hroom (by simp [hrun]) (by simp) ?_
    (fun i _ => by simp) ?_
  · intro r hr
    exact hregs r (by intro h; apply hr; simp [h])
  · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC]
    regs_simp []
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem on_tag_double (b : UInt64) :
    (numberWords (.double b)).1.toBitVec = 0x6400000000000000#64 := rfl

/-- The bits of a Clinger quotient have the sign bit clear. -/
theorem on_clinger_lt (sig f : Nat) : SimdJson.Model.Stage2.clingerBits sig f < 2 ^ 63 := by
  unfold SimdJson.Model.Stage2.clingerBits SimdJson.Model.Stage2.nearestBits decimalToBinary64
  by_cases hm : sig = 0
  · simp [hm]
  · simp only [hm, beq_iff_eq, if_false, Bool.false_eq_true, Nat.zero_add]
    cases h : binary64Bits (sig * 10 ^ (-(f : Int)).toNat) (10 ^ (-(-(f : Int))).toNat) with
    | none => simp
    | some r =>
      have := SimdJson.Proofs.Number.binary64Bits_lt h
      simp only [Option.map_some, Option.getD_some]
      rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      omega

set_option maxHeartbeats 1000000 in
/-- **The Clinger conversion and the two tape words** (`ucvtf d0, x14; fdiv d0, d0, d1;
    fmov x14, d0; orr x14, x14, x11, lsl #63; stp x26, x14, [x4], #16`) at `base + k`. -/
theorem on_clinger_store {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State) (k : BitVec 64)
    (sig f : Nat) (neg : Bool) (hwf : c.WellFormed)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) = some (.fmovGprVec true 1#2 0#2 3#3 14#5 0#5))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.fpDataProc2 1#2 1#5 1#4 0#5 0#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 0#5 14#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 11#5) .LSL 63))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.stp .W64 (.gpr 26#5) (.gpr 14#5) (.PostIndex (.gpr 4#5) 16#64)))
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hv1 : s.readVReg128 1#5 = (BitVec.ofNat 64 (Stage2Tables.pow10Double f)).zeroExtend 128)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hs : sig < 10 ^ 14) (hf1' : 1 ≤ f) (hf13 : f ≤ 13)
    (hnext : ∀ t : State, t.pc = base + (k + 20#64) →
      InvExceptPC base c entry .objCont
        (pushNumber σ (.double (UInt64.ofNat (SimdJson.Model.Stage2.signBit neg +
          SimdJson.Model.Stage2.clingerBits sig f))))
        (pushData d σ.tape.size 0x6400000000000000#64
          (UInt64.ofNat (SimdJson.Model.Stage2.signBit neg +
            SimdJson.Model.Stage2.clingerBits sig f)).toBitVec) t →
      (∀ r : Reg, r ∉ [Reg.x4, .x14] → t.readReg64 r = s.readReg64 r) →
      SepWP (machineCode base) (returnAddress entry) t
        (LiveMemory base c entry
          (pushData d σ.tape.size 0x6400000000000000#64
            (UInt64.ofNat (SimdJson.Model.Stage2.signBit neg +
              SimdJson.Model.Stage2.clingerBits sig f)).toBitVec)) post) :
    SepWP (machineCode base) (returnAddress entry) s (LiveMemory base c entry d) post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hcl : (fpDiv64 (evalIntToFp64_64 true (BitVec.ofNat 64 sig))
      (BitVec.ofNat 64 (Stage2Tables.pow10Double f))).toNat =
      SimdJson.Model.Stage2.clingerBits sig f := clinger sig f hs hf1' hf13
  have hw : (fpDiv64 (evalIntToFp64_64 true (BitVec.ofNat 64 sig))
      (BitVec.ofNat 64 (Stage2Tables.pow10Double f))).toNat < 2 ^ 63 := by
    rw [hcl]; exact on_clinger_lt sig f
  rw [sign_or neg _ hw, hcl]
  have hx26 : s.readReg64 .x26 = 0x6400000000000000#64 := by
    have := hinv.x26; simpa using this
  refine on_stp_push base c entry σ d _ (k + 16#64) 26#5 14#5
    (.double (UInt64.ofNat (SimdJson.Model.Stage2.signBit neg +
      SimdJson.Model.Stage2.clingerBits sig f))) hwf ?_ hroom rfl (by simp [hrun]) hf4
    (by rw [on_tag_double]; simp [← hx26])
    (by simp; rfl) ?_
  · refine on_keep (Or.inr (Or.inl rfl)) hinv (by simp [hrun]) (by simp) ?_ (fun i hi => ?_)
    · intro r hr
      have : r ≠ .x14 := by intro h; subst h; simp at hr
      simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
    · have : i ≠ 0#5 := by intro h; subst h; simp at hi
      simp [this]
  · intro t ht hinvt hregt
    refine hnext t (by rw [ht, BitVec.add_assoc]; rfl) hinvt ?_
    intro r hr
    have h4 : r ≠ .x4 := by intro h; subst h; simp at hr
    have h14 : r ≠ .x14 := by intro h; subst h; simp at hr
    rw [hregt r h4]
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h14]

end SimdJson.Stage2
