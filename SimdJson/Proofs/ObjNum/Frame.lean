import SimdJson.Proofs.ObjNum.Decodes
import SimdJson.Proofs.Stage2ObjLit
import SimdJson.Proofs.NumRoutines.ElFacts
import SimdJson.Proofs.Stage2NumTail
import SimdJson.Proofs.Stage2NumMantInt
import SimdJson.Proofs.Stage2NumMantFrac
import SimdJson.Proofs.Stage2NumberPure
import SimdJson.Proofs.Stage2Clinger

/-!
# Numbers in objects: frame lemmas and the model's step

* `on_keep`: `InvExceptPC` survives code writing only temporaries and `v0`–`v7`;
* `on_inv_cont`: from `Inv` at a member value to `InvExceptPC` at `.objCont` (same model state);
* `on_step`: the model's step at a number member value is `numberValue … |>.map pushNumber`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue numberAt terminatedAt)

/-- `InvExceptPC` at an after-scalar point survives code that writes only temporaries, `x30`,
    the flags and `v0`–`v7`. -/
theorem on_keep {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s)
    (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :
    InvExceptPC base c entry cont σ d t := by
  unfold InvExceptPC at *
  have k : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r hr; simp only [Arm64.State.readReg64_setPC]; exact hregs r hr
  have kv : ∀ i : BitVec 5, 8 ≤ i.toNat →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i := by
    intro i hi; simp only [State.readVReg128_setPC]; exact hv i hi
  have kv' : ∀ j : Nat, 16 ≤ j → j ≤ 25 →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) := by
    intro j h1 h2; exact kv _ (by simp; omega)
  exact
    { ok := hinv.ok, sized := hinv.sized, pc := by simp,
      running := by simp [hrun], sp := by simp [hsp]; simpa using hinv.sp,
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
      x9 := fun p hp => by rcases hcont with h | h | h <;> subst h <;> simp at hp,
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

/-- `StateOk` at a member value gives it at `.objCont` (less is reserved there). -/
theorem on_ok_cont {c : Call} {p : Nat} {σ : S}
    (hok : StateOk c (inputOf c.input) (.objValue p) σ) :
    StateOk c (inputOf c.input) .objCont σ := by
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  exact ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
    hok.count_le,
    by show σ.str.size + 0 ≤ 3 * ((inputOf c.input).idx.getD (σ.k - 1) 0 + 1); omega, hok.bs_le, hok.bs_first,
    fun p hp => by simp at hp, fun _ => hok.chain (by simp), fun _ => hok.root_open (by simp)⟩

/-- From `Inv` at a member value to `InvExceptPC` at `.objCont` for the same model state. -/
theorem on_inv_cont {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S} {d : Data}
    {s : State} (hinv : Inv base c entry (.objValue p) σ d s) :
    InvExceptPC base c entry .objCont σ d s := by
  unfold InvExceptPC
  exact inv_transfer hinv (on_ok_cont hinv.ok) (by simp) (by simpa using hinv.running)
    (by simp) (fun r _ => by simp) (fun i => by simp) (by simpa using hinv.x2)
    (by simpa using hinv.x29) (fun p hp => by simp at hp) rfl rfl rfl rfl rfl

/-- **The model's step at a number member value.** -/
theorem on_step (inp : Input) (p : Nat) (σ : S)
    (hcls : Stage2Tables.valueClass (byte inp p).toNat = 1 ∨
      Stage2Tables.valueClass (byte inp p).toNat = 8) :
    step inp (.objValue p) σ =
      match numberValue inp p false with
      | none => .fail
      | some dn => .next .objCont (pushNumber σ dn) := by
  simp only [step, SimdJson.Model.Stage2.value, hcls, true_or, or_true, if_true,
    numberValue, Bool.false_eq_true, if_false]
  cases numberAt inp p with
  | none => rfl
  | some x =>
    obtain ⟨dn, q⟩ := x
    simp only [Option.bind_some]
    cases terminatedAt inp q <;> rfl

end SimdJson.Stage2
