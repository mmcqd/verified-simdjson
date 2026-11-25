import SimdJson.Proofs.NumRoutines.Push
import SimdJson.Proofs.NumRoutines.ElTail

/-!
# Glue for `el_routine`: `Inv` through the routine's clobbers, the result word, bounds
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords signBit elGeneral
  ElResult clz64)
open SimdJson.Format.Stage2Tables (powerOfFive128)

/-- `InvExceptPC` survives a stretch of code that writes only temporaries and `v0`–`v2`. -/
theorem inv_keep {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s)
    (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 3 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :
    InvExceptPC base c entry cont σ d t := by
  unfold InvExceptPC at *
  have k : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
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

/-- The value word: the bits ORed with the sign bit. -/
theorem sign_or (neg : Bool) (w : BitVec 64) (hw : w.toNat < 2 ^ 63) :
    w ||| ((if neg then 1#64 else 0#64) <<< 63) = (UInt64.ofNat (signBit neg + w.toNat)).toBitVec := by
  have hw' : w.ult (BitVec.ofNat 64 (2 ^ 63)) = true := by simp [BitVec.ult]; omega
  cases neg
  · simp only [signBit, Bool.false_eq_true, if_false, Nat.zero_add, UInt64.toBitVec_ofNat]
    apply BitVec.eq_of_toNat_eq
    have : w ||| 0#64 <<< 63 = w := by bv_decide
    rw [this]; simp
  · simp only [signBit, if_true, UInt64.toBitVec_ofNat]
    have : w ||| 1#64 <<< 63 = w + BitVec.ofNat 64 (2 ^ 63) := by bv_decide
    rw [this]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    show _ = (UInt64.ofNat (2 ^ 63 + w.toNat)).toNat
    simp only [UInt64.toNat_ofNat']
    omega

theorem sign_zero (neg : Bool) :
    (if neg then 1#64 else 0#64) <<< 63 = (UInt64.ofNat (signBit neg)).toBitVec := by
  cases neg <;> rfl

theorem ite_value {c : Prop} [Decidable c] {v b : Nat}
    (h : (if c then ElResult.infinite else .value v) = .value b) : ¬ c ∧ v = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h; injection h with h; exact ⟨hc, h⟩

theorem natRound_lt {m : Nat} {e : Int} {b : Nat} (h : natRound m e = .value b) : b < 2 ^ 63 := by
  unfold natRound at h
  dsimp only at h
  have hm : ∀ x : Nat, x % 2 ^ 52 < 2 ^ 52 := fun x => Nat.mod_lt _ (by decide)
  by_cases hc : (m + m % 2) / 2 = 2 ^ 53
  · rw [if_pos hc, if_pos hc] at h
    obtain ⟨h1, h2⟩ := ite_value h
    have := hm (2 ^ 52)
    omega
  · rw [if_neg hc, if_neg hc] at h
    obtain ⟨h1, h2⟩ := ite_value h
    have := hm ((m + m % 2) / 2)
    omega

/-- Every double `elGeneral` produces has its sign bit clear. -/
theorem elGeneral_value_lt (sig : Nat) (q : Int) (b : Nat) (h0 : 0 < sig) (h : sig < 2 ^ 64)
    (h1 : -342 ≤ q) (h2 : q ≤ 308) (hv : elGeneral sig q = .value b) : b < 2 ^ 63 := by
  rw [← elMain_eq sig q h0 h h1 h2] at hv
  unfold elMainR at hv
  split at hv
  · cases hv
  · have he0 := e0_toInt sig q h0 h h1 h2
    have hF := fdiv_bounds q h1 h2
    have hlz := clz64_le sig
    rw [elTailR_eq _ _ _ _ (by rw [he0]; omega) (by rw [he0]; omega), natTail_eq] at hv
    split at hv
    · split at hv <;> cases hv
    · split at hv
      · cases hv
      · exact natRound_lt hv

end SimdJson.Stage2
