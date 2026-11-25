import SimdJson.Proofs.ArrNum.Model
import SimdJson.Proofs.NumRoutines.Push
import SimdJson.Proofs.Stage2StrHandlers
import SimdJson.Proofs.NumTail.Table

/-!
# The array number handler: after the number

* `an_stp_push`: `stp xA, xB, [x4], #16` of the two words of `numberWords dn` gives
  `InvExceptPC … .arrCont (pushNumber σ dn)`;
* `an_after_cont`: at `.Larray_continue` after the number;
* `an_after_comma`: at an `ARR_COMMA_VALUE` site after the number, its byte being `,`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue isStructural)
open SimdJson.Stage2.NumMant (numRd numRd_lt)
open SimdJson.Proofs.Stage2Prog

/-- `InvExceptPC` at an after-scalar point, at a state already at that point, is `Inv`. -/
theorem an_inv_of_except {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S}
    {d : Data} {t : State} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d t)
    (hpc : t.pc = ctlPC base (inputOf c.input) cont) :
    Inv base c entry cont σ d t := by
  unfold InvExceptPC at hinv
  refine inv_congr_x30 hcont hinv (by simp [hpc]) (by simpa using hinv.running) (by simp)
    (fun r _ => by simp) (fun i => by simp)

/-- **The two tape words of a number**: `stp xA, xB, [x4], #16`. -/
theorem an_stp_push {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State) (k : BitVec 64)
    (ra rb : BitVec 5) (dn : DomNumber) (hwf : c.WellFormed)
    (hinv : InvExceptPC base c entry .arrCont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf : (machineCode base).fetch (base + k) =
      some (.stp .W64 (.gpr ra) (.gpr rb) (.PostIndex (.gpr 4#5) 16#64)))
    (ha : s.readReg64 (.gpr ra) = (numberWords dn).1.toBitVec)
    (hb : s.readReg64 (.gpr rb) = (numberWords dn).2.toBitVec)
    (hnext : ∀ t : State, t.pc = base + (k + 4#64) →
      InvExceptPC base c entry .arrCont (pushNumber σ dn)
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
  refine inv_push dn (Or.inl rfl) hinv hroom (by simp [hrun]) (by simp) ?_ (fun i _ => by simp) ?_
  · intro r hr
    exact hregs r (by intro h; apply hr; simp [h])
  · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC]
    regs_simp []
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-- **At `.Larray_continue` after the number.** -/
theorem an_after_cont (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (t : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (dn : DomNumber)
    (hwf : c.WellFormed) (hcls : classAt (inputOf c.input) p ∈ [1, 8])
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d t)
    (hpc : t.pc = base + Stage2Labels.array_continue)
    (hcase : numberValue (inputOf c.input) p false = some dn ∨
      (numberValue (inputOf c.input) p false = none ∧ σ.k = c.indices.size))
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p) σ)) :
    Run base c entry r t (LiveMemory base c entry d) := by
  have hi : Inv base c entry .arrCont (pushNumber σ dn) d t :=
    an_inv_of_except (Or.inl rfl) hinv (by rw [hpc]; rfl)
  rw [an_step _ _ _ hcls] at hres hcont
  rcases hcase with h | ⟨h, hk⟩
  · rw [h] at hcont
    exact hcont _ _ _ _ (Reach.here _ _) hi
  · rw [h] at hres
    rw [result_fail hres]
    exact arr_cont_limit hwf hi hk

/-- **At an `ARR_COMMA_VALUE` site after the number**, the byte after it being `,`. -/
theorem an_after_comma (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (t : State) (r : Option (Array UInt64 × Array UInt8)) (k : BitVec 64) (p : Nat)
    (dn : DomNumber) (q : Nat) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p ∈ [1, 8])
    (hpc : t.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 2#5) 4#64)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset .sp (.gpr 11#5) .UXTX 3)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.br (.gpr 12#5)))
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d t)
    (hnext : AnNext c σ p dn q) (hq : numRd c q = 0x2c)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p) σ)) :
    Run base c entry r t (LiveMemory base c entry d) := by
  rw [an_step _ _ _ hcls] at hres hcont
  have hk' : (pushNumber σ dn).k = σ.k := rfl
  rcases hnext with ⟨hv, hqn, hidx⟩ | ⟨hv, hk⟩
  · rw [hv] at hres hcont
    have hb : byte (inputOf c.input) q = 0x2c := by rw [← numRd_lt c hqn]; exact hq
    obtain ⟨hlt, hiq⟩ := hidx (by rw [hb]; rfl)
    refine arr_comma_value_spec base c entry (pushNumber σ dn) d t r k hwf hpc hf0 hf1 hf2 hf3
      hf4 hf5 hf6 hinv ?_ (result_next hres)
      (fun ctl' σ' d' s' hr hi => hcont _ _ _ _ (Reach.later hr) hi)
    intro h
    have e : c.indices[(pushNumber σ dn).k]'h = c.indices[σ.k]'hlt := rfl
    rw [e, hiq, hb]
  · rw [hv] at hres
    rw [result_fail hres]
    have hstep : step (inputOf c.input) .arrCont (pushNumber σ dn) = .fail := by
      simp only [step, next_none (c := c) (σ := pushNumber σ dn) (by rw [hk']; omega)]
    refine arr_comma_value_spec base c entry (pushNumber σ dn) d t none k hwf hpc hf0 hf1 hf2 hf3
      hf4 hf5 hf6 hinv (fun h => absurd h (by rw [hk']; omega)) (by rw [hstep]; exact Result.fail) ?_
    intro ctl' σ' d' s' hreach
    rw [hstep] at hreach
    cases hreach

end SimdJson.Stage2
