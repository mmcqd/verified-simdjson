import SimdJson.Proofs.StringSlow.LongTail

/-!
# Pure facts for the end of `.Lstring_slow`

The tape word, the model state after a string (`StateOk`), the control-character flag.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts pushString)

theorem string_word_or (x : BitVec 64) (hx : x.toNat < 2 ^ 56) :
    (x ||| 0x2200000000000000#64) = 0x2200000000000000#64 + x := by
  have : x < 0x100000000000000#64 := by
    rw [BitVec.lt_def]; simpa using hx
  bv_decide

theorem string_word_eq (n : Nat) (hn : n < 2 ^ 56) :
    (BitVec.ofNat 64 n ||| 0x2200000000000000#64) = (Tape.word Tape.tagString n).toBitVec := by
  rw [string_word_or _ (by simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [Tape.word, Tape.tagString, BitVec.toNat_add]

/-- `StateOk` after appending a string whose closing quote `q` is index entry `σ.k`. -/
theorem stateOk_string {c : Call} {cont : Ctl} {σ : S} (hcont : AfterScalar cont)
    (hok : StateOk c (inputOf c.input) cont σ) (hk : σ.k < c.indices.size)
    (content : List UInt8) (ctrl : Bool) (bs p : Nat)
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hpq : p < c.indices[σ.k])
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1)) (hlen : content.length + 1 ≤ c.indices[σ.k] - p)
    (hbs : bs ≤ (inputOf c.input).bytes.size)
    (hfirst : ∀ i, c.indices[σ.k] ≤ i → i < bs → byte (inputOf c.input) i ≠ 0x5c) :
    StateOk c (inputOf c.input) cont (pushString { σ with k := σ.k + 1 } content ctrl bs) := by
  have hpw : pendingWords cont = 0 := by rcases hcont with h | h | h <;> subst h <;> rfl
  have hps : pendingStrBytes cont = 0 := by rcases hcont with h | h | h <;> subst h <;> rfl
  have hq : (inputOf c.input).idx.getD σ.k 0 = c.indices[σ.k] := idx_getD_eq c hk
  have htr := hok.tape_room
  have hsr := hok.str_room
  rw [hpw] at htr
  rw [hps] at hsr
  refine
    { k_pos := by simp [pushString]
      k_le := by simp [pushString]; exact hk
      tape_room := by simp [pushString, hpw]; omega
      tape_pos := by simp [pushString]
      scope_lt := by simp [pushString]; have := hok.scope_lt; omega
      count_le := by simp [pushString]; have := hok.count_le; omega
      str_room := by
        simp only [pushString, hps, Array.size_append, List.size_toArray, List.length_append,
          SimdJson.Model.Stage2.le32, List.length_cons, List.length_nil, Nat.add_sub_cancel, hq]
        omega
      bs_le := by simpa [pushString] using hbs
      bs_first := by
        intro i hi hb
        simp only [pushString, Nat.add_sub_cancel, hq] at hi hb
        exact hfirst i hi hb
      value_at := fun p' h => by rcases hcont with h' | h' | h' <;> subst h' <;> simp at h
      chain := fun h => by
        simp only [pushString]
        exact ((hok.chain h).push _).mono_k (by omega)
      root_open := hok.root_open }

end SimdJson.Stage2
