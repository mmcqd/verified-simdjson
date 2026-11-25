import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Stage2NumberInterface

/-!
# Pushing a number: `Inv` at the control point after it

Shared by the number routines: once the two tape words of `numberWords dn` are written at
`x4` and `x4` is advanced by 16, with every register `Inv` mentions intact, `Inv` holds at the
same (after-scalar) control point for `pushNumber σ dn`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords)
open SimdJson.Proofs.Stage1Loop (u64Set)

/-- The memory contents after the two stores. -/
def pushData (d : Data) (m : Nat) (w1 w2 : BitVec 64) : Data :=
  { d with tape := u64Set (u64Set d.tape m w1) (m + 1) w2 }

theorem stateOk_push {c : Call} {cont : Ctl} {σ : S} (dn : DomNumber) (hcont : AfterScalar cont)
    (hok : StateOk c (inputOf c.input) cont σ) (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) :
    StateOk c (inputOf c.input) cont (pushNumber σ dn) := by
  have hpw : pendingWords cont = 0 := by
    rcases hcont with h | h | h <;> subst h <;> rfl
  have hps : pendingStrBytes cont = 0 := by
    rcases hcont with h | h | h <;> subst h <;> rfl
  have hsz : (pushNumber σ dn).tape.size = σ.tape.size + 2 := by
    simp [pushNumber]
  refine
    { k_pos := hok.k_pos, k_le := hok.k_le, tape_room := ?_, tape_pos := ?_, scope_lt := ?_,
      count_le := hok.count_le, str_room := hok.str_room, bs_le := hok.bs_le,
      bs_first := hok.bs_first, value_at := hok.value_at, chain := ?_,
      root_open := hok.root_open }
  · rw [hsz, hpw]; exact hroom
  · rw [hsz]; omega
  · rw [hsz]; have := hok.scope_lt; exact Nat.lt_of_lt_of_le this (by omega)
  · intro hne
    exact ((hok.chain hne).push _).push _

theorem inv_push {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (dn : DomNumber) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s) (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1)
    (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 3 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i)
    (h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2))) :
    InvExceptPC base c entry cont (pushNumber σ dn)
      (pushData d σ.tape.size (numberWords dn).1.toBitVec (numberWords dn).2.toBitVec) t := by
  unfold InvExceptPC at *
  have k : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r hr; simp only [Arm64.State.readReg64_setPC]; exact hregs r hr
  have kv : ∀ i : BitVec 5, 8 ≤ i.toNat →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i := by
    intro i hi; simp only [State.readVReg128_setPC]; exact hv i (by omega)
  have kv' : ∀ j : Nat, 16 ≤ j → j ≤ 25 →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) := by
    intro j h1 h2; exact kv _ (by simp; omega)
  have hsz : (pushNumber σ dn).tape.size = σ.tape.size + 2 := by simp [pushNumber]
  refine
    { ok := stateOk_push dn hcont hinv.ok hroom, sized := ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩, pc := by simp,
      running := by simp [hrun], sp := by simp [hsp]; simpa using hinv.sp,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (kv i h1).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := by simp only [Arm64.State.readReg64_setPC, h4, hsz],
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
      tape := ?_, str := hinv.str, sp_aligned := hinv.sp_aligned }
  intro i hi h1
  simp only [pushData, u64Set]
  rw [hsz] at hi
  by_cases him : i = σ.tape.size + 1
  · subst him
    simp only [if_true]
    congr 1
    simp only [pushNumber]
    simp [Array.getElem_push]
  · by_cases hm : i = σ.tape.size
    · subst hm
      simp only [if_neg him, if_true]
      congr 1
      simp only [pushNumber]
      simp [Array.getElem_push]
    · rw [if_neg him, if_neg hm, hinv.tape i (by omega) h1]
      congr 1
      simp only [pushNumber]
      rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt (by omega)]

end SimdJson.Stage2
