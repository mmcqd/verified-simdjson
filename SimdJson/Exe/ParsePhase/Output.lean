import SimdJson.Exe.Interface
import SimdJson.Proofs.PipelineLemmas

/-!
# Parse phase: what the output decodes to (pure)

The program writes `[nwords] [nstr]`, the first `nwords` tape words and the `nstr` bytes of the
string buffer. `pp_decodeOutput`: `decodeOutput` of those bytes is `decodeTape` of the tape image
the Stage 2 contract talks about.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Bridge (inputBytes)

theorem pp_toByteArray_size (l : List (BitVec 8)) : (toByteArray l).size = l.length := by
  simp [toByteArray, ByteArray.size]

theorem pp_inputBytes_toByteArray (l : List (BitVec 8)) : inputBytes (toByteArray l) = l := by
  simp [inputBytes, toByteArray, List.map_map]
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem pp_get!_toByteArray (pre mid post : List (BitVec 8)) (k : Nat) (hk : k < mid.length) :
    (toByteArray (pre ++ mid ++ post)).get! (pre.length + k) = UInt8.ofBitVec mid[k] := by
  have h : pre.length + k < (pre ++ mid ++ post).length := by simp; omega
  simp only [toByteArray, ByteArray.get!]
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  simp only [List.map_append, List.append_assoc, List.getElem?_toArray]
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hk)]
  simp [hk]

theorem pp_u64le (pre post : List (BitVec 8)) (v : BitVec 64) :
    u64le (toByteArray (pre ++ unpack64 v ++ post)) pre.length = v.toNat := by
  have g : ∀ k (hk : k < 8), ((toByteArray (pre ++ unpack64 v ++ post)).get! (pre.length + k)).toNat
      = v.toNat / 2 ^ (8 * k) % 256 := by
    intro k hk
    rw [pp_get!_toByteArray pre (unpack64 v) post k (by simpa using hk)]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> subst h <;>
      simp [unpack64, BitVec.extractLsb'_toNat] <;> rfl
  unfold u64le
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldr_append,
    List.foldr_cons, List.foldr_nil]
  rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega), g 4 (by omega),
    g 5 (by omega), g 6 (by omega), g 7 (by omega)]
  have := v.isLt
  simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- The bytes the program writes on success: header, the first `n` tape words, string buffer. -/
def outBytes (n : Nat) (f : Nat → BitVec 64) (str : List (BitVec 8)) : List (BitVec 8) :=
  unpack64 (BitVec.ofNat 64 n) ++ unpack64 (BitVec.ofNat 64 str.length) ++ Stage2.u64Bytes n f ++
    str

theorem pp_outBytes_length (n : Nat) (f : Nat → BitVec 64) (str : List (BitVec 8)) :
    (outBytes n f str).length = 16 + 8 * n + str.length := by
  simp [outBytes, SimdJson.Pipeline.u64Bytes_length']; omega

theorem pp_decodeOutput (n : Nat) (f : Nat → BitVec 64) (str : List (BitVec 8))
    (h : 16 + 8 * n + str.length < 2 ^ 64) :
    decodeOutput (toByteArray (outBytes n f str)) = decodeTape (Stage2.tapeImage f str n) := by
  have hsz : (toByteArray (outBytes n f str)).size = 16 + 8 * n + str.length := by
    rw [pp_toByteArray_size, pp_outBytes_length]
  have h0 : u64le (toByteArray (outBytes n f str)) 0 = n := by
    have e := pp_u64le [] (unpack64 (BitVec.ofNat 64 str.length) ++ Stage2.u64Bytes n f ++ str)
      (BitVec.ofNat 64 n)
    simp only [List.nil_append, List.length_nil, ← List.append_assoc] at e
    rw [outBytes, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h8 : u64le (toByteArray (outBytes n f str)) 8 = str.length := by
    have e := pp_u64le (unpack64 (BitVec.ofNat 64 n)) (Stage2.u64Bytes n f ++ str)
      (BitVec.ofNat 64 str.length)
    simp only [unpack64_length, ← List.append_assoc] at e
    rw [outBytes, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hw : ∀ i, i < n → u64le (toByteArray (outBytes n f str)) (16 + 8 * i) = (f i).toNat := by
    intro i hi
    have e1 := SimdJson.Pipeline.u64Bytes_add i (n - i) f
    rw [Nat.add_sub_cancel' (by omega)] at e1
    have e2 := SimdJson.Pipeline.u64Bytes_succ' (n - i - 1) (fun j => f (i + j))
    rw [show n - i - 1 + 1 = n - i by omega] at e2
    have e := pp_u64le (unpack64 (BitVec.ofNat 64 n) ++ unpack64 (BitVec.ofNat 64 str.length) ++
      Stage2.u64Bytes i f) (Stage2.u64Bytes (n - i - 1) (fun j => f (i + (j + 1))) ++ str) (f i)
    simp only [List.length_append, unpack64_length, SimdJson.Pipeline.u64Bytes_length'] at e
    rw [show 8 + 8 + 8 * i = 16 + 8 * i by omega] at e
    rw [outBytes, e1, e2]
    simp only [Nat.add_zero, List.append_assoc] at e ⊢
    exact e
  have hstr : (toByteArray (outBytes n f str)).extract (16 + 8 * n)
      (16 + 8 * n + str.length) = toByteArray str := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    simp only [toByteArray, List.extract_toArray, List.extract_eq_drop_take]
    refine congrArg List.toArray ?_
    rw [← List.map_drop, ← List.map_take]
    refine congrArg (List.map UInt8.ofBitVec) ?_
    have e : outBytes n f str =
        (unpack64 (BitVec.ofNat 64 n) ++ unpack64 (BitVec.ofNat 64 str.length) ++
          Stage2.u64Bytes n f) ++ str := rfl
    rw [e, List.drop_append_of_le_length (by simp [SimdJson.Pipeline.u64Bytes_length']; omega)]
    rw [List.drop_eq_nil_of_le (by simp [SimdJson.Pipeline.u64Bytes_length']; omega),
      List.nil_append, show 16 + 8 * n + str.length - (16 + 8 * n) = str.length by omega,
      List.take_length]
  unfold decodeOutput
  rw [if_neg (by omega)]
  simp only [h0, h8, hsz]
  rw [if_neg (by omega)]
  rw [hstr]
  unfold Stage2.tapeImage
  refine congrArg decodeTape ?_
  have hW : (Array.range n).map (fun i => UInt64.ofNat (u64le (toByteArray (outBytes n f str)) (16 + 8 * i))) =
      (Array.range n).map (fun i => UInt64.ofBitVec (f i)) := by
    apply Array.ext (by simp)
    intro i h1 _
    simp only [Array.size_map, Array.size_range] at h1
    simp only [Array.getElem_map, Array.getElem_range]
    rw [hw i h1]
    apply UInt64.toBitVec_inj.mp
    simp
  rw [hW]
  rfl

/-- Cutting the string buffer of the tape image is taking a prefix of the bytes. -/
theorem pp_tapeImage_take (n : Nat) (f : Nat → BitVec 64) (str : List (BitVec 8)) (e : Nat) :
    Stage2.tapeImage f (str.take e) n =
      { Stage2.tapeImage f str n with strbuf := (Stage2.tapeImage f str n).strbuf.extract 0 e } := by
  simp only [Stage2.tapeImage]
  congr 1
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  simp only [List.extract_toArray, List.extract_eq_drop_take, List.drop_zero, Nat.sub_zero,
    List.map_take]

/-- **What the output decodes to**, now that the program writes the string buffer only up to
    `e`: the header `[n] [e]`, the first `n` tape words and the first `e` string bytes decode as
    the tape image with its string buffer cut at `e`. -/
theorem pp_decodeOutput_used (n : Nat) (f : Nat → BitVec 64) (str : List (BitVec 8)) (e : Nat)
    (he : e ≤ str.length) (h : 16 + 8 * n + e < 2 ^ 64) :
    decodeOutput (toByteArray (unpack64 (BitVec.ofNat 64 n) ++ unpack64 (BitVec.ofNat 64 e) ++
        Stage2.u64Bytes n f ++ str.take e)) =
      decodeTape { Stage2.tapeImage f str n with
        strbuf := (Stage2.tapeImage f str n).strbuf.extract 0 e } := by
  have hl : (str.take e).length = e := by rw [List.length_take]; omega
  have := pp_decodeOutput n f (str.take e) (by rw [hl]; omega)
  rw [outBytes, hl, pp_tapeImage_take] at this
  exact this

/-! ## `Correct` for the two outcomes -/

theorem pp_correct_reject (stdin : List (BitVec 8)) (hsz : stdin.length < inputLimit)
    (h : (parseJson (toByteArray stdin)).bind toDom = none) :
    Correct (toByteArray stdin) 1 (toByteArray []) := by
  unfold Correct
  rw [pp_toByteArray_size, if_neg (by omega), h]
  exact ⟨rfl, rfl⟩

theorem pp_correct_accept (stdin : List (BitVec 8)) (hsz : stdin.length < inputLimit) (v : DomValue)
    (h : (parseJson (toByteArray stdin)).bind toDom = some v) (out : List (BitVec 8))
    (hd : decodeOutput (toByteArray out) = some v) :
    Correct (toByteArray stdin) 0 (toByteArray out) := by
  unfold Correct
  rw [pp_toByteArray_size, if_neg (by omega), h]
  exact ⟨rfl, hd⟩

theorem pp_reject_utf8 (input : ByteArray) (h : ¬ isValidUtf8 input = true) :
    (parseJson input).bind toDom = none := by
  unfold parseJson
  rw [if_neg h]
  rfl

end SimdJson.Exe.ParsePhase
