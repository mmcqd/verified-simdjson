import SimdJson.Proofs.StrInline.InvStr

/-!
# Stage 2 strings, inline copy: the tape word and `StateOk` after a string
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts pushString)

/-- The tape word of a string: `('"' << 56) | offset`. -/
theorem string_word (a : BitVec 64) (off : Nat) (hoff : off < 2 ^ 56) :
    (a + BitVec.ofNat 64 off - a ||| 0x2200000000000000#64) =
      (Tape.word Tape.tagString off).toBitVec := by
  have e : a + BitVec.ofNat 64 off - a = BitVec.ofNat 64 off := by bv_omega
  rw [e]
  have hx : BitVec.ofNat 64 off < 0x100000000000000#64 := by
    rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]; omega
  have h2 : (BitVec.ofNat 64 off ||| 0x2200000000000000#64) =
      BitVec.ofNat 64 off + 0x2200000000000000#64 := by
    generalize BitVec.ofNat 64 off = x at hx ⊢; bv_decide
  rw [h2]
  show _ = BitVec.ofNat 64 (Tape.tagString.toNat * 2 ^ 56 + off)
  rw [show Tape.tagString.toNat * 2 ^ 56 = 2449958197289549824 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem stateOk_stringI {c : Call} {cont : Ctl} {σ : S} {p q : Nat}
    (hcont : AfterScalar cont) (hok : StateOk c (inputOf c.input) cont σ)
    (hk : σ.k < c.indices.size) (hQ : c.indices[σ.k] = q) (hpq : p < q)
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1)) (hcl : (contentOf c p q).length = q - p - 1)
    (hpw : pendingWords cont = 0) :
    StateOk c (inputOf c.input) cont (pushString
      { σ with k := σ.k + 1 } (contentOf c p q) ((contentOf c p q).any (· < 0x20)) σ.bs) := by
  have hps : pendingStrBytes cont = 0 := by rcases hcont with h | h | h <;> subst h <;> rfl
  have hgq : (inputOf c.input).idx.getD (σ.k + 1 - 1) 0 = q := by
    rw [Nat.add_sub_cancel, idx_getD_eq c hk, hQ]
  have htr := hok.tape_room
  have hkn : σ.k < (inputOf c.input).idx.size := hk
  have hsc := hok.scope_lt
  have hcn := hok.count_le
  refine ⟨Nat.le_add_left 1 σ.k, hkn, ?_, ?_, ?_, ?_, ?_, hok.bs_le,
    bs_first_of hok (σ.k + 1) (by omega) (by omega), ?_,
    fun h => ((hok.chain h).push _).mono_k (Nat.le_succ σ.k), fun h => hok.root_open h⟩
  · simp only [pushString, Array.size_push, hpw] at htr ⊢; omega
  · simp only [pushString, Array.size_push]; omega
  · simp only [pushString, Array.size_push]; omega
  · simp only [pushString]; omega
  · simp only [pushString, Array.size_append, List.size_toArray, List.length_append,
      hps, hgq, hcl]
    have : (SimdJson.Model.Stage2.le32 (q - p - 1)).length = 4 := rfl
    simp only [this, List.length_singleton]
    omega
  · intro p' hp'
    rcases hcont with h | h | h <;> subst h <;> simp only [reduceCtorEq, or_self] at hp'

end SimdJson.Stage2
