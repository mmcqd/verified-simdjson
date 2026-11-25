import SimdJson.Proofs.ArrNum.Close
import SimdJson.Proofs.ArrNum.Bounds
import SimdJson.Proofs.NumTail.ElExec
import SimdJson.Proofs.NumMant.EntryA

/-!
# The array number handler: the handler's context

`AnCtx`: the handler started in state `s₀` at `.arrValue p` in model state `σ`, with the model's
result `r` and the continuation hypothesis. `AnKeeps s₀ t`: from `s₀` to `t` only the number
code's scratch registers (`x10 … x15`, `x30`), the flags and `v0 … v7` changed. Together they give
`InvExceptPC` at `.arrCont` for `σ` (`an_inv_cont`), the state every tail continues from.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue index_facts)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps)

/-- The array number handler's context. -/
structure AnCtx (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s₀ : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) : Prop where
  wf : c.WellFormed
  cls : classAt (inputOf c.input) p ∈ [1, 8]
  inv : Inv base c entry (.arrValue p) σ d s₀
  res : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p) σ) r
  cont : Continues base c entry r (step (inputOf c.input) (.arrValue p) σ)

/-- What the number code may change. -/
def AnKeeps (s₀ t : State) : Prop :=
  t.status = .Running ∧ t.sp = s₀.sp ∧
  (∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15, .x30] →
    t.readReg64 r = s₀.readReg64 r) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → t.readVReg128 i = s₀.readVReg128 i)

theorem AnKeeps.trans {s t u : State} (h1 : AnKeeps s t) (h2 : AnKeeps t u) : AnKeeps s u :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun i hi => (h2.2.2.2 i hi).trans (h1.2.2.2 i hi)⟩

theorem an_keeps_num {s t : State} (h : NumKeeps s t) : AnKeeps s t := by
  refine ⟨h.1, h.2.1, fun r hr => h.2.2.1 r ?_, h.2.2.2⟩
  intro hm; apply hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
  rcases hm with h | h | h | h | h | h <;> simp [h]

theorem an_keeps_vt {ws : List Reg} {vs : List (BitVec 5)} {s t : State} (h : KeepsVT ws vs s t)
    (hws : ∀ r, r ∈ ws → r ∈ [Reg.x10, .x11, .x12, .x13, .x14, .x15, .x30])
    (hvs : ∀ i, i ∈ vs → i.toNat < 8) : AnKeeps s t := by
  refine ⟨h.1, h.2.1, fun r hr => h.2.2.1 r (fun hm => hr (hws r hm)), fun i hi => ?_⟩
  exact h.2.2.2 i (fun hm => by have := hvs i hm; omega)

theorem AnCtx.p_lt {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {s₀ : State}
    {r : Option (Array UInt64 × Array UInt8)} {p : Nat} (h : AnCtx base c entry σ d s₀ r p) :
    p < c.input.size := by
  have hok := h.inv.ok
  have hk1 := hok.k_pos
  have hkn := hok.k_le
  have hv := hok.value_at p (Or.inl rfl)
  have hj : σ.k - 1 < c.indices.size := by
    have : (inputOf c.input).idx.size = c.indices.size := rfl
    omega
  rw [idx_getD_eq c hj] at hv
  rw [← hv]
  exact (index_facts c.input).2 _ hj

theorem AnCtx.room {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {s₀ : State}
    {r : Option (Array UInt64 × Array UInt8)} {p : Nat} (h : AnCtx base c entry σ d s₀ r p) :
    σ.tape.size + 2 ≤ 2 * σ.k + 1 := by
  have := h.inv.ok.tape_room
  simpa [pendingWords] using this

/-- `InvExceptPC` at `.arrCont` from the handler's start, after the number code. -/
theorem an_inv_cont {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ t : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (hk : AnKeeps s₀ t) :
    InvExceptPC base c entry .arrCont σ d t := by
  have hinv := hctx.inv
  have hok := hinv.ok
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hok' : StateOk c (inputOf c.input) .arrCont σ :=
    ⟨hok.k_pos, hok.k_le, by simp only [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
      hok.count_le, by simp only [pendingStrBytes]; omega, hok.bs_le, hok.bs_first,
      fun p hp => by simp at hp, fun _ => hok.chain (by simp), fun _ => hok.root_open (by simp)⟩
  obtain ⟨hrun, hsp, hregs, hv⟩ := hk
  have k : ∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      (t.setPC (ctlPC base (inputOf c.input) .arrCont)).readReg64 r = s₀.readReg64 r := by
    intro r hr; simp only [Arm64.State.readReg64_setPC]; exact hregs r hr
  have kv : ∀ i : BitVec 5, 8 ≤ i.toNat →
      (t.setPC (ctlPC base (inputOf c.input) .arrCont)).readVReg128 i = s₀.readVReg128 i := by
    intro i hi; simp only [State.readVReg128_setPC]; exact hv i hi
  have kv' : ∀ j : Nat, 16 ≤ j → j ≤ 25 →
      (t.setPC (ctlPC base (inputOf c.input) .arrCont)).readVReg128 (BitVec.ofNat 5 j) =
        s₀.readVReg128 (BitVec.ofNat 5 j) := by
    intro j h1 h2; exact kv _ (by simp; omega)
  exact
    { ok := hok', sized := hinv.sized, pc := by simp,
      running := by simp [hrun], sp := by simp [hsp]; exact hinv.sp,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (kv i h1).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := (k .x4 (by simp)).trans hinv.x4,
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [kv' 25 (by omega) (by omega)]; exact hinv.v25,
      x9 := fun p hp => by simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (kv' 16 (by omega) (by omega)).trans hinv.v16,
      v17 := (kv' 17 (by omega) (by omega)).trans hinv.v17,
      v18 := (kv' 18 (by omega) (by omega)).trans hinv.v18,
      v19 := (kv' 19 (by omega) (by omega)).trans hinv.v19,
      v20 := (kv' 20 (by omega) (by omega)).trans hinv.v20,
      v21 := (kv' 21 (by omega) (by omega)).trans hinv.v21,
      v22 := (kv' 22 (by omega) (by omega)).trans hinv.v22,
      v23 := (kv' 23 (by omega) (by omega)).trans hinv.v23,
      v24 := (kv' 24 (by omega) (by omega)).trans hinv.v24,
      tape := hinv.tape, str := hinv.str, sp_aligned := hinv.sp_aligned }

/-- `w9` still holds the number's position. -/
theorem AnCtx.x9 {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {s₀ t : State}
    {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (hk : AnKeeps s₀ t) :
    t.readReg64 .x9 = BitVec.ofNat 64 p :=
  (hk.2.2.1 .x9 (by simp)).trans (hctx.inv.x9 p (Or.inl rfl)).1

/-- `.Lfail` reached from inside the number code. -/
theorem an_fail_at {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ t : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (hk : AnKeeps s₀ t)
    (hpc : t.pc = base + Stage2Labels.fail) :
    Run base c entry none t (LiveMemory base c entry d) := by
  have hinv := hctx.inv
  exact fail_exit base c entry d t hpc hk.1 (hk.2.1.trans hinv.sp) hinv.sp_aligned
    ((hk.2.2.1 .x18 (by simp)).trans hinv.x18)
    (fun i h1 h2 => (hk.2.2.2 i h1).trans (hinv.vregs i h1 h2)) hinv.sized

/-- The model fails on the number: `r = none`. -/
theorem AnCtx.none_of {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p)
    (hv : numberValue (inputOf c.input) p false = none) : r = none := by
  have h := hctx.res
  rw [an_step _ _ _ hctx.cls, hv] at h
  exact result_fail h

end SimdJson.Stage2
