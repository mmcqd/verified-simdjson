import SimdJson.Proofs.Number.FastScan
import SimdJson.Proofs.Number.Clinger
import SimdJson.Proofs.Number.Results

/-!
# From the extended input back to the input

The fast parser reads `ext inp pad`; the model reads `inp`. A number found on the extended input
that ends inside `inp` is the model's number (`specNum_local`); one that reaches past the end of
`inp` consists, up to the end of `inp`, of number characters, so the model has no terminated
number there (`numberValue_none_of_run`).
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem elFast_eq (hInline : ElInlineCorrectStatement) (hGeneral : ElGeneralCorrectStatement)
    (inp : Input) (p : Nat) (neg : Bool) (sig : Nat) (e : Int) (h64 : sig < 2 ^ 64)
    (hfb : exactFallback inp p = decimalToBinary64 neg sig e) :
    elFast inp p neg sig e = decimalToBinary64 neg sig e := by
  unfold elFast
  by_cases h0 : sig = 0
  · subst h0; rw [dtb_eq_nearestBits]; simp
  have h0' : (sig == 0) = false := by simpa using h0
  simp only [h0', Bool.false_eq_true, ite_false]
  rw [dtb_eq_nearestBits, if_neg h0]
  cases hI : elInline sig e with
  | some b =>
    rw [hInline sig e b (by omega) h64 hI]; rfl
  | none =>
    exact elSlow_eq hGeneral inp p neg sig e (by omega) h64 _ rfl
      (by rw [hfb, dtb_eq_nearestBits, if_neg h0])

theorem numberValue_none_of_run (inp : Input) (p : Nat) (hp : p < inp.bytes.size)
    (hall : ∀ k, p ≤ k → k < inp.bytes.size → isNumberChar (byte inp k) = true) :
    numberValue inp p false = none := by
  rw [numberValue_eq_spec inp p false hp]
  cases hs : specNum inp p with
  | none => rfl
  | some r =>
    obtain ⟨nm, q⟩ := r
    have hq := specNum_le inp hp hs
    have hpq := (specNum_chars inp p hs).1
    simp only [Option.bind_some, Bool.false_eq_true, ite_false]
    have : terminatedAt inp q = false := by
      unfold terminatedAt
      by_cases hqn : q < inp.bytes.size
      · simp [hqn, not_terminator_of_numberChar _ (hall q (by omega) hqn)]
      · simp [hqn]
    rw [this]; rfl

theorem byte_agree (inp : Input) (pad : List UInt8) (q : Nat) (hq : q < inp.bytes.size) :
    ∀ k, k ≤ q → byte (ext inp pad) k = byte inp k :=
  fun k hk => byte_ext_lt inp pad (by omega)

theorem numberValue_none_of_ext (inp : Input) (pad : List UInt8) (p : Nat)
    (hp : p < inp.bytes.size) (h : numberValue (ext inp pad) p false = none) :
    numberValue inp p false = none := by
  rw [numberValue_eq_spec inp p false hp]
  cases hs : specNum inp p with
  | none => rfl
  | some r =>
    obtain ⟨nm, q⟩ := r
    simp only [Option.bind_some, Bool.false_eq_true, ite_false]
    by_cases ht : terminatedAt inp q = true
    · rw [if_pos ht]
      have hqn : q < inp.bytes.size := by simp [terminatedAt] at ht; exact ht.1
      have hpJ : p < (ext inp pad).bytes.size := by rw [ext_size]; omega
      have hsJ := specNum_local inp (ext inp pad) p q hqn (by rw [ext_size]; omega)
        (fun k hk => (byte_agree inp pad q hqn k hk).symm) hs
      rw [numberValue_eq_spec _ p false hpJ, hsJ] at h
      simp only [Option.bind_some, Bool.false_eq_true, ite_false] at h
      have htJ : terminatedAt (ext inp pad) q = true := by
        simp [terminatedAt] at ht ⊢
        refine ⟨by rw [ext_size]; omega, ?_⟩
        rw [byte_ext_lt inp pad hqn]; exact ht.2
      rw [if_pos htJ] at h
      exact h
    · rw [if_neg ht]

/-- The common conclusion when the fast parser emits a number. -/
theorem emit_ok (inp : Input) (pad : List UInt8) (p : Nat) (hp : p < inp.bytes.size)
    (hpad : pad.length = 64) {nm : JsonNumber} {q : Nat}
    (hs : specNum (ext inp pad) p = some (nm, q)) (ht : isTerminator (byte (ext inp pad) q) = true)
    (hq : q ≤ p + 27) (d : DomNumber) (hd : q < inp.bytes.size → toDomNumber nm = some d) :
    p < q ∧ q ≤ p + 27 ∧
      (∀ i, p ≤ i → i < q → i < inp.bytes.size → isScalarByte (byte inp i) = true) ∧
      (q < inp.bytes.size → numberAt inp p = some (d, q) ∧ terminatedAt inp q = true) ∧
      (inp.bytes.size ≤ q → numberValue inp p false = none) := by
  obtain ⟨hpq, hchars⟩ := specNum_chars _ p hs
  refine ⟨hpq, hq, fun i h1 h2 h3 => ?_, fun hqn => ?_, fun hqn => ?_⟩
  · have := hchars i h1 h2
    rw [byte_ext_lt inp pad h3] at this
    exact isScalarByte_of_numberChar _ this
  · have hsI := specNum_local (ext inp pad) inp p q (by rw [ext_size]; omega) hqn
      (byte_agree inp pad q hqn) hs
    refine ⟨?_, ?_⟩
    · rw [numberAt_eq_spec inp p hp, hsI]
      simp [hd hqn]
    · simp [terminatedAt, hqn]
      rw [← byte_ext_lt inp pad hqn]; exact ht
  · apply numberValue_none_of_run inp p hp
    intro k h1 h2
    rw [← byte_ext_lt inp pad h2]
    exact hchars k h1 (by omega)

theorem toDom_int (neg : Bool) (v : Nat) (hv : v < 10 ^ 18) :
    toDomNumber { negative := neg, mantissa := v, exponent := 0, integral := true } =
      some (.int (if neg then -(v : Int) else v)) := by
  have : v < 2 ^ 63 := by
    have : 10 ^ 18 < 2 ^ 63 := by decide
    omega
  unfold toDomNumber
  cases neg
  · simp [this]
  · simp [show v ≤ 2 ^ 63 by omega]

theorem toDom_clinger (neg : Bool) (sig f : Nat) (hs : sig < 10 ^ 14) :
    toDomNumber { negative := neg, mantissa := sig, exponent := -(f : Int), integral := false } =
      some (.double (UInt64.ofNat (signBit neg + clingerBits sig f))) := by
  unfold toDomNumber clingerBits
  simp only [Bool.false_eq_true, ite_false]
  rw [dtb_eq_nearestBits]
  by_cases h0 : sig = 0
  · subst h0
    have : nearestBits 0 (-(f : Int)) = some 0 := by unfold nearestBits decimalToBinary64; simp
    simp [this]
  · have h47 : sig < 2 ^ 47 := by
      have : 10 ^ 14 < 2 ^ 47 := by decide
      omega
    obtain ⟨b, hb⟩ := nearestBits_isSome sig f h47
    rw [if_neg h0, hb]; rfl

end SimdJson.Proofs.Number
