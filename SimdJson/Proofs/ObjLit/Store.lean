import SimdJson.Proofs.ObjLit.Tail

/-!
# Stage 2 objects: a literal's handler after its tape word is written

The object versions of `inv_push1`, `lit_after_store`, `lit_mismatch_fail`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

/-- **`Inv` after a scalar's one tape word, in an object**: from `Inv` at the member value, the
    machine state `s'` (which wrote the word to tape cell `σ.tape.size` and advanced `x4`,
    touching only scratch registers otherwise) is at `.objCont` (up to its `pc`) with the word
    pushed. -/
theorem ol_inv_push1 {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {p0 : Nat}
    {s s' : State} (w : UInt64)
    (hinv : Inv base c entry (.objValue p0) σ d s)
    (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hx4 : s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1))) :
    InvExceptPC base c entry .objCont { σ with tape := σ.tape.push w }
      { d with tape := u64Set d.tape σ.tape.size w.toBitVec } s' := by
  unfold InvExceptPC
  have hok := hinv.ok
  have k : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      (s'.setPC (ctlPC base (inputOf c.input) .objCont)).readReg64 r = s.readReg64 r := by
    intro r hr; simp [hregs r hr]
  have hv' : ∀ i : BitVec 5,
      (s'.setPC (ctlPC base (inputOf c.input) .objCont)).readVReg128 i = s.readVReg128 i := by
    intro i; simp [hv]
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hok' : StateOk c (inputOf c.input) .objCont { σ with tape := σ.tape.push w } :=
    ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, by simp,
      by simp; have := hok.scope_lt; omega, hok.count_le,
      by show σ.str.size + 0 ≤ 3 * ((inputOf c.input).idx.getD (σ.k - 1) 0 + 1); omega,
      hok.bs_le, hok.bs_first,
      fun p hp => by simp at hp, fun _ => (hok.chain (by simp)).push w,
      fun _ => hok.root_open (by simp)⟩
  refine
    { ok := hok',
      sized := ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩,
      pc := by simp, running := by simp [hrun'], sp := by simp [hsp']; exact hinv.sp,
      sp_aligned := hinv.sp_aligned,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (hv' i).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := by simp [hx4],
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [hv']; exact hinv.v25,
      x9 := fun p hp => by simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (hv' _).trans hinv.v16, v17 := (hv' _).trans hinv.v17, v18 := (hv' _).trans hinv.v18,
      v19 := (hv' _).trans hinv.v19, v20 := (hv' _).trans hinv.v20, v21 := (hv' _).trans hinv.v21,
      v22 := (hv' _).trans hinv.v22, v23 := (hv' _).trans hinv.v23, v24 := (hv' _).trans hinv.v24,
      tape := ?_,
      str := hinv.str }
  intro i hi h1
  simp only [Array.size_push] at hi
  simp only [u64Set]
  by_cases he : i = σ.tape.size
  · subst he; simp
  · rw [if_neg he, Array.getElem_push_lt (by omega)]
    exact hinv.tape i (by omega) h1

/-- The model fails on a member-value literal the kernel did not match. -/
theorem ol_lit_mismatch_fail (c : Call) (σ : S) (p0 : Nat) (tag : UInt8) (lit : List UInt8)
    (r : Option (Array UInt64 × Array UInt8))
    (hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) = some (tag, lit))
    (i : Nat) (hi : i < lit.length) (hne : padByte c (p0 + i) ≠ (lit.getD i 0).toBitVec)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.objValue p0) σ) r) : r = none := by
  have hstep : step (inputOf c.input) (.objValue p0) σ = .fail := by
    show SimdJson.Model.Stage2.value _ _ _ _ _ = _
    rw [value_lit _ _ _ _ _ _ _ hlitof, spells_false c p0 lit i hi hne]
    rfl
  rw [hstep] at hres
  exact result_fail hres

/-- **A literal in an object, from its tape store on**: the handler started in state `s₀` at
    `.objValue p0`, matched the literal's bytes, wrote its tape word to cell `σ.tape.size`, and is
    now at the tail site `base + k` (see `ol_lit_tail_spec`) with `w15` the byte after the
    literal. -/
theorem ol_after_store (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ s : State) (r : Option (Array UInt64 × Array UInt8)) (k o1 o2 : BitVec 64) (p0 : Nat)
    (tag : UInt8) (lit : List UInt8) (hwf : c.WellFormed)
    (hinv : Inv base c entry (.objValue p0) σ d s₀)
    (hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) = some (tag, lit))
    (hL : 0 < lit.length)
    (hscal : ∀ i, i < lit.length → SimdJson.Model.Stage2.isScalarByte (lit.getD i 0) = true)
    (hmatch : ∀ i, i < lit.length → padByte c (p0 + i) = (lit.getD i 0).toBitVec)
    (hpc : s.pc = base + k) (hrun : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s.readReg64 r = s₀.readReg64 r)
    (hv : ∀ i : BitVec 5, s.readVReg128 i = s₀.readVReg128 i)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)))
    (hx15 : s.readReg64 .x15 = (padByte c (p0 + lit.length)).zeroExtend 64)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 44#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bCond .NE 164#64))
    (hcommaK : OlCommaKey base c entry { σ with tape := σ.tape.push (Tape.word tag 0) }
      { d with tape := u64Set d.tape σ.tape.size (Tape.word tag 0).toBitVec } (k + 8#64))
    (hf9 : (machineCode base).fetch (base + (k + 168#64)) =
      some (.ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 15#5) .UXTX 0)))
    (hf10 : (machineCode base).fetch (base + (k + 172#64)) = some (.cbz .W32 false (.gpr 14#5) o1))
    (hf11 : (machineCode base).fetch (base + (k + 176#64)) = some (.b o2))
    (ho1 : base + (k + 172#64) + o1 = base + Stage2Labels.fail)
    (ho2 : base + (k + 176#64) + o2 = base + Stage2Labels.object_continue)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.objValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.objValue p0) σ)) :
    Run base c entry r s
      (LiveMemory base c entry { d with tape := u64Set d.tape σ.tape.size (Tape.word tag 0).toBitVec }) := by
  have hstep : step (inputOf c.input) (.objValue p0) σ =
      if SimdJson.Model.Stage2.spells (inputOf c.input) p0 lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p0 + lit.length)
        then .next .objCont { σ with tape := σ.tape.push (Tape.word tag 0) } else .fail :=
    value_lit _ _ _ _ _ _ _ hlitof
  rw [hstep] at hres hcont
  have hinv' := ol_inv_push1 (s' := s) (Tape.word tag 0) hinv hrun hsp hregs hv hx4
  exact ol_lit_tail_spec base c entry _ _ s r k o1 o2 p0 lit hwf hpc hf0 hf1 hcommaK hf9 hf10
    hf11 ho1 ho2 hinv' hL (hinv.ok.value_at p0 (Or.inr rfl)) hscal hmatch hx15 hres hcont

end SimdJson.Stage2
