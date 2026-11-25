import SimdJson.Proofs.ObjNum.CloseLimit

/-!
# Numbers in objects: the three ways on after the number's tape words

Once the fast parser has emitted `dn` (`fastNumber … = .emit dn q`) and its two tape words are
written (`InvExceptPC` at `.objCont` for `pushNumber σ dn`), the code goes on by the byte at `q`:

* `on_fin_comma`: `,` → the site's `OBJ_COMMA_KEY` (given as `OlCommaKey`);
* `on_fin_close`: `}` → `add x2, x2, #4; b .Lobj_close` (the `}`'s index entry skipped unread);
* `on_fin_cont`: another terminator → `b .Lobject_continue`.

In each case, when the number ran into the padding (`size ≤ q`), the model fails and the code
fails too (on the sentinels, past the last index entry).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber isTerminator isStructural)
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- The hypotheses of the handler that every part of its proof uses. -/
structure OnSetup (base : BitVec 64) (c : Call) (entry : State) (p : Nat) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) : Prop where
  wf : c.WellFormed
  hp : p < c.input.size
  k1 : 1 ≤ σ.k
  kn : σ.k ≤ c.indices.size
  pat : (inputOf c.input).idx.getD (σ.k - 1) 0 = p
  room : σ.tape.size + 2 ≤ 2 * σ.k + 1
  step_eq : step (inputOf c.input) (.objValue p) σ =
    match numberValue (inputOf c.input) p false with
    | none => .fail
    | some dn => .next .objCont (pushNumber σ dn)
  res : Result (inputOf c.input) (step (inputOf c.input) (.objValue p) σ) r
  cont : Continues base c entry r (step (inputOf c.input) (.objValue p) σ)

theorem OnSetup.emit {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} (hS : OnSetup base c entry p σ r)
    {dn : DomNumber} {q : Nat} (hf : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) :
    OnEmit c σ p dn q :=
  on_emit c σ p dn q hS.wf hS.hp hS.k1 hS.kn hS.pat hf

/-- The model's step when the number is in the input. -/
theorem OnSetup.step_some {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} (hS : OnSetup base c entry p σ r) {dn : DomNumber}
    (h : numberValue (inputOf c.input) p false = some dn) :
    step (inputOf c.input) (.objValue p) σ = .next .objCont (pushNumber σ dn) := by
  rw [hS.step_eq, h]

/-- The model fails: `r = none`. -/
theorem OnSetup.r_none {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} (hS : OnSetup base c entry p σ r)
    (h : numberValue (inputOf c.input) p false = none) : r = none := by
  have := hS.res
  rw [hS.step_eq, h] at this
  exact result_fail this

/-- **`b .Lobject_continue`** after the number. -/
theorem on_fin_cont {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State} {dn : DomNumber} {q : Nat}
    {k o : BitVec 64} (hS : OnSetup base c entry p σ r)
    (hf : fastNumber (inputOf c.input) (numRd c) p = .emit dn q)
    (hinv : InvExceptPC base c entry .objCont (pushNumber σ dn) d s)
    (hpc : s.pc = base + k)
    (hfetch : (machineCode base).fetch (base + k) = some (.b o))
    (ho : base + k + o = base + Stage2Labels.object_continue) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hE := hS.emit hf
  have hrun : s.status = .Running := by simpa [InvExceptPC] using hinv.running
  unfold Run
  refine step_b hpc hrun hfetch ?_
  rw [ho]
  have hinv' : Inv base c entry .objCont (pushNumber σ dn) d
      (s.setPC (base + Stage2Labels.object_continue)) := hinv
  by_cases hq : q < c.input.size
  · have hst := hS.step_some (hE.inside hq).1
    exact hS.cont _ _ _ _ (by rw [hst]; exact Reach.here _ _) hinv'
  · have ho := hE.outside (by omega)
    rw [hS.r_none ho.1]
    exact obj_cont_limit hS.wf hinv' ho.2

/-- **`,`: the site's `OBJ_COMMA_KEY`** after the number. -/
theorem on_fin_comma {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State} {dn : DomNumber} {q : Nat}
    {kc : BitVec 64} (hS : OnSetup base c entry p σ r)
    (hf : fastNumber (inputOf c.input) (numRd c) p = .emit dn q)
    (hq : numRd c q = 0x2c)
    (hK : OlCommaKey base c entry (pushNumber σ dn) d kc)
    (hinv : InvExceptPC base c entry .objCont (pushNumber σ dn) d s)
    (hpc : s.pc = base + kc) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hE := hS.emit hf
  by_cases hin : q < c.input.size
  · have hI := hE.inside hin
    have hst := hS.step_some hI.1
    have hres := hS.res
    have hcont := hS.cont
    rw [hst] at hres hcont
    refine hK s r hpc hinv ?_ (result_next hres)
      (fun ctl' σ' d' s' hr hi => hcont _ _ _ _ (Reach.later hr) hi)
    intro h
    obtain ⟨h1, h2⟩ := hE.next hin (by rw [hq]; decide)
    show byte (inputOf c.input) c.indices[σ.k] = 0x2c
    rw [h2, ← hI.2.1, hq]
  · have ho := hE.outside (by omega)
    have hr := hS.r_none ho.1
    subst hr
    have hk : (pushNumber σ dn).k = c.indices.size := ho.2
    have hstep : step (inputOf c.input) .objCont (pushNumber σ dn) = .fail := by
      simp only [step, next_none (c := c) (σ := pushNumber σ dn) (by omega)]
    refine hK s none hpc hinv (fun h => absurd h (by omega)) (by rw [hstep]; exact Result.fail) ?_
    intro ctl' σ' d' s' hreach
    rw [hstep] at hreach
    cases hreach

/-- `StateOk` at `.objClose` after skipping the `}` entry. -/
theorem on_stateOk_close {c : Call} {σ₁ : S} (hok : StateOk c (inputOf c.input) .objCont σ₁)
    (hlt : σ₁.k < c.indices.size) :
    StateOk c (inputOf c.input) .objClose { σ₁ with k := σ₁.k + 1 } := by
  have hk1 := hok.k_pos
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hm1 := idx_getD_lt c (a := σ₁.k - 1) (b := σ₁.k) (by omega) hlt
  refine ⟨by simp, by show σ₁.k + 1 ≤ c.indices.size; omega,
    by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
    by simp; have := hok.count_le; omega, ?_, hok.bs_le,
    bs_first_of hok _ (by simp) (by simp; omega),
    fun p hp => by simp at hp,
    fun _ => (hok.chain (by simp)).mono_k (by simp), fun _ => hok.root_open (by simp)⟩
  simp only [pendingStrBytes, Nat.add_sub_cancel]
  omega

set_option maxHeartbeats 1000000 in
/-- **`}`: `add x2, x2, #4; b .Lobj_close`** after the number. -/
theorem on_fin_close {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State} {dn : DomNumber} {q : Nat}
    {k o : BitVec 64} (hS : OnSetup base c entry p σ r)
    (hf : fastNumber (inputOf c.input) (numRd c) p = .emit dn q)
    (hq : numRd c q = 0x7d)
    (hinv : InvExceptPC base c entry .objCont (pushNumber σ dn) d s)
    (hpc : s.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 4#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.b o))
    (ho : base + (k + 4#64) + o = base + Stage2Labels.obj_close) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hE := hS.emit hf
  unfold InvExceptPC at hinv
  have hrun : s.status = .Running := by simpa using hinv.running
  have hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k) := by
    have := hinv.x2; simp only [Arm64.State.readReg64_setPC] at this; exact this
  have hnowrap := hS.wf.idx_no_wrap
  have hkn := hS.kn
  have hx2' : c.idx + BitVec.ofNat 64 (4 * σ.k) + 4#64 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  unfold Run
  wp_step
  refine step_b (by simp [BitVec.add_assoc]) (by simp [hrun]) hf1 ?_
  rw [ho]
  by_cases hin : q < c.input.size
  · have hI := hE.inside hin
    have hst := hS.step_some hI.1
    have hcont := hS.cont
    rw [hst] at hcont
    obtain ⟨hlt, hidx⟩ := hE.next hin (by rw [hq]; decide)
    have hb : byte (inputOf c.input) (inputOf c.input).idx[σ.k] = 0x7d := by
      show byte (inputOf c.input) c.indices[σ.k] = 0x7d
      rw [hidx, ← hI.2.1, hq]
    have hst2 : step (inputOf c.input) .objCont (pushNumber σ dn) =
        .next .objClose { pushNumber σ dn with k := σ.k + 1 } := by
      have hlt' : σ.k < (inputOf c.input).idx.size := hlt
      have hb' : ∀ h : σ.k < (inputOf c.input).idx.size,
          byte (inputOf c.input) ((inputOf c.input).idx[σ.k]'h) = 0x7d := fun _ => hb
      simp only [step, SimdJson.Model.Stage2.next, show (pushNumber σ dn).k = σ.k from rfl,
        dif_pos hlt', hb']
      rfl
    refine hcont _ _ _ _ (Reach.later (by rw [hst2]; exact Reach.here _ _)) ?_
    refine inv_transfer hinv (on_stateOk_close hinv.ok hlt) (by simp [ctlPC]) (by simp [hrun])
      (by simp) ?_ (fun i => by simp) (by regs_simp [hx2'])
      (by have h := hinv.x29; simp only [Arm64.State.readReg64_setPC] at h
          simp only [Arm64.State.readReg64_setPC]
          rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ (by decide)]; exact h)
      (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
    intro r hr
    have : r ≠ .x2 := by intro h; subst h; simp at hr
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
  · have ho := hE.outside (by omega)
    rw [hS.r_none ho.1]
    refine on_close_limit hS.wf hinv ho.2 (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp)
      (by regs_simp [hx2']; rfl)
    intro r hr
    have : r ≠ .x2 := by intro h; subst h; simp at hr
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]

end SimdJson.Stage2
