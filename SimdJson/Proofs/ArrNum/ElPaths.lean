import SimdJson.Proofs.ArrNum.ShortTail
import SimdJson.Proofs.Stage2NumTail

/-!
# The array number handler: around an inline Eisel–Lemire conversion

* `an_el_model`: the model's `fastNumber` after a mantissa and exponent `sig · 10^e`, by the
  three ways of `elFast` (zero, inline, routine);
* `an_el_zero`: the zero label `lsl x14, x11, #63; stp x26, x14, [x4], #16; b join`;
* `an_el_slow`: the slow label `mov x10, x13; bl .Leisel_lemire_fast; b join`, by the contract
  `ElRoutineStatement`;
* `an_el_done`: `InvExceptPC` after the inline conversion's two stores.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant isTerminator isExpChar FastScan
  signBit elFast elSlow elInline)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-- The model after a mantissa with exponent: `elFast` decides. -/
theorem an_el_model (c : Call) (p sig : Nat) (e : Int) (q : Nat)
    (hF : fastScan (numRd c) p = .el sig e q) :
    fastNumber (inputOf c.input) (numRd c) p =
      match elFast (inputOf c.input) p (numRd c p == 0x2d) sig e with
      | some bits => .emit (.double bits) q
      | none => .fail := by
  unfold fastNumber; rw [hF]; rfl

theorem an_elFast_zero (inp : Input) (p : Nat) (neg : Bool) (e : Int) :
    elFast inp p neg 0 e = some (UInt64.ofNat (signBit neg)) := by
  simp [elFast]

theorem an_elFast_inline (inp : Input) (p : Nat) (neg : Bool) (sig : Nat) (e : Int) (bits : Nat)
    (h0 : 0 < sig) (h : elInline sig e = some bits) :
    elFast inp p neg sig e = some (UInt64.ofNat (signBit neg + bits)) := by
  have : (sig == 0) = false := by simp; omega
  simp [elFast, this, h]

theorem an_elFast_slow (inp : Input) (p : Nat) (neg : Bool) (sig : Nat) (e : Int)
    (h0 : 0 < sig) (h : elInline sig e = none) :
    elFast inp p neg sig e = elSlow inp p neg sig e := by
  have : (sig == 0) = false := by simp; omega
  simp [elFast, this, h]

/-- **The zero label** (`lsl x14, x11, #63; stp x26, x14, [x4], #16; b join`): signed zero. -/
theorem an_el_zero (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (t : State) (zpc o jpc : BitVec 64)
    (hpc : t.pc = base + zpc) (hk : AnKeeps s₀ t)
    (hx11 : t.readReg64 .x11 = negBit (numRd c) p)
    (hf0 : (machineCode base).fetch (base + zpc) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 11#5) 1 0))
    (hf1 : (machineCode base).fetch (base + (zpc + 4#64)) =
      some (.stp .W64 (.gpr 26#5) (.gpr 14#5) (.PostIndex (.gpr 4#5) 16#64)))
    (hf2 : (machineCode base).fetch (base + (zpc + 8#64)) = some (.b o))
    (ho : base + (zpc + 8#64) + o = jpc)
    (J : ∀ (d' : Data) (t' : State),
      InvExceptPC base c entry .arrCont
        (pushNumber σ (.double (UInt64.ofNat (signBit (numRd c p == 0x2d))))) d' t' →
      t'.pc = jpc → Run base c entry r t' (LiveMemory base c entry d')) :
    Run base c entry r t (LiveMemory base c entry d) := by
  have hrun := hk.1
  have h26 : t.readReg64 .x26 = 0x6400000000000000#64 :=
    (hk.2.2.1 .x26 (by simp)).trans hctx.inv.x26
  unfold Run
  wp_step
  refine an_stp_push base c entry σ d _ (zpc + 4#64) 26#5 14#5
    (.double (UInt64.ofNat (signBit (numRd c p == 0x2d)))) hctx.wf (an_inv_cont hctx ?_)
    hctx.room (by simp [BitVec.add_assoc]) (by simp [hrun]) hf1 (by regs_simp [h26]; rfl) ?_ ?_
  · an_keeps hk
  · regs_simp [hx11]
    unfold negBit
    exact sign_zero _
  · intro t' htpc htinv _
    have hrt : t'.status = .Running := by have := htinv.running; simpa using this
    refine step_b (by rw [htpc]; simp [BitVec.add_assoc]) hrt hf2 ?_
    rw [ho]
    exact J _ _ (an_except_setPC _ htinv) (by simp)

/-- **The slow label** (`mov x10, x13; bl .Leisel_lemire_fast; b join`). -/
theorem an_el_slow (hEl : ElRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (t : State) (spc o3 o4 jpc : BitVec 64)
    (sig : Nat) (e : Int)
    (hpc : t.pc = base + spc) (hk : AnKeeps s₀ t)
    (hx14 : t.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : t.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : t.readReg64 .x11 = negBit (numRd c) p)
    (hf0 : (machineCode base).fetch (base + spc) =
      some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 13#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (spc + 4#64)) = some (.bl o3))
    (hf2 : (machineCode base).fetch (base + (spc + 8#64)) = some (.b o4))
    (ho3 : base + (spc + 4#64) + o3 = base + Stage2Labels.eisel_lemire_fast)
    (ho4 : base + (spc + 8#64) + o4 = jpc)
    (hnone : elSlow (inputOf c.input) p (numRd c p == 0x2d) sig e = none → r = none)
    (J : ∀ (bits : UInt64) (d' : Data) (t' : State),
      elSlow (inputOf c.input) p (numRd c p == 0x2d) sig e = some bits →
      InvExceptPC base c entry .arrCont (pushNumber σ (.double bits)) d' t' →
      t'.pc = jpc → Run base c entry r t' (LiveMemory base c entry d')) :
    Run base c entry r t (LiveMemory base c entry d) := by
  have hrun := hk.1
  have hx9 := hctx.x9 hk
  unfold Run
  wp_step
  refine step_bl (by simp [BitVec.add_assoc]) (by simp [hrun]) hf1 ?_
  rw [ho3]
  refine hEl base c entry .arrCont σ d _ r p sig e (numRd c p == 0x2d) hctx.wf (Or.inl rfl)
    (an_inv_cont hctx ?_) (by simp) hctx.room hctx.p_lt (by regs_simp [hx9]) hsig
    (by regs_simp [hx14]) he1 he2 (by regs_simp [hx13]) (by regs_simp [hx11]; rfl) ?_
  · an_keeps hk
  · unfold RoutineReturns
    cases hS : elSlow (inputOf c.input) p (numRd c p == 0x2d) sig e with
    | none => exact hnone hS
    | some bits =>
      intro d' s' hinv' hpc'
      have hrt : s'.status = .Running := by have := hinv'.running; simpa using this
      refine step_b (by rw [hpc']; regs_simp []; simp [BitVec.add_assoc]) hrt hf2 ?_
      rw [ho4]
      exact J bits d' _ hS (an_except_setPC _ hinv') (by simp)

/-- `InvExceptPC` after the inline conversion's two stores. -/
theorem an_el_done {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) {t t' : State} (n : Nat)
    (hk : AnKeeps s₀ t) (hkv : KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] t t')
    (h4 : t'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2))) :
    InvExceptPC base c entry .arrCont (pushNumber σ (.double (UInt64.ofNat n)))
      { d with
        tape := u64Set (u64Set d.tape σ.tape.size 0x6400000000000000#64) (σ.tape.size + 1)
          (BitVec.ofNat 64 n) } t' := by
  have := inv_push (.double (UInt64.ofNat n)) (Or.inl rfl) (an_inv_cont hctx hk) hctx.room
    hkv.1 hkv.2.1
    (fun r hr => hkv.2.2.1 r (by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h]))
    (fun i hi => hkv.2.2.2 i (by
      intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp at hi)) h4
  exact this

/-- `AnKeeps` through an exit of the inline conversion or the exponent parser. -/
theorem an_keeps_el {s₀ t t' : State} {ws : List Reg} {vs : List (BitVec 5)}
    (hk : AnKeeps s₀ t) (hkv : KeepsVT ws vs t t')
    (hws : ∀ r, r ∈ ws → r ∈ [Reg.x10, .x11, .x12, .x13, .x14, .x15, .x30])
    (hvs : ∀ i, i ∈ vs → i.toNat < 8) : AnKeeps s₀ t' :=
  hk.trans (an_keeps_vt hkv hws hvs)

end SimdJson.Stage2
