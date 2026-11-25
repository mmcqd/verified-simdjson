import SimdJson.Exe.Interface
import SimdJson.Proofs.PipelineLemmas

/-!
# Parse phase: bytes as words, and Stage 1's stack frame as bytes

* `wordAt`, `pp_u64Bytes_wordAt`: a list of `8 k` bytes is the byte image of `k` words;
* `pp_stack_eq`: `Stage1.StackFrame sp f` is 304 bytes below `sp`, and any 304 bytes there are
  a frame (`pp_frame_of_bytes`, `pp_bytes_of_frame`).
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf extraMem s1xStack)
open SimdJson.Proofs.Stage1Ring (ringMem)
open SimdJson.Proofs.TailCopyAsm (bytesAt CalleeSaved frameSlots)

/-- The little-endian word in the first 8 bytes of `l` (missing bytes read as `0`). -/
def pack8 (l : List (BitVec 8)) : BitVec 64 :=
  l.getD 7 0 ++ l.getD 6 0 ++ l.getD 5 0 ++ l.getD 4 0 ++ l.getD 3 0 ++ l.getD 2 0 ++
    l.getD 1 0 ++ l.getD 0 0

/-- Word `i` of the byte list `l`. -/
def wordAt (l : List (BitVec 8)) (i : Nat) : BitVec 64 := pack8 (l.drop (8 * i))

theorem pp_u64Bytes_wordAt (k : Nat) :
    ∀ l : List (BitVec 8), l.length = 8 * k → Stage2.u64Bytes k (wordAt l) = l := by
  induction k with
  | zero =>
    intro l h
    rw [List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)]
    rfl
  | succ k ih =>
    intro l h
    match l, h with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, h =>
      rw [SimdJson.Pipeline.u64Bytes_succ']
      have e0 : wordAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 =
          b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 := rfl
      have e1 : (fun i => wordAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (i + 1)) =
          wordAt rest := by
        funext i
        unfold wordAt
        rw [show 8 * (i + 1) = 8 * i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
        simp only [List.drop_succ_cons]
      rw [e0, e1, unpack64_pack64, ih rest (by simp at h; omega)]
      rfl

/-- A frame built from 8 words (ring, the four slots at `32..56`), the scratch block, and 22
    words (`x19..x26`, `d8..d15`, `x27..x30`, `tailRem`, the slot at `296`). -/
def mkFrame (gA gC : Nat → BitVec 64) (sc : List (BitVec 8)) (h : sc.length = 64) :
    Stage1.Frame where
  ring := fun i => gA i.val
  slot32 := gA 4
  slot40 := gA 5
  slot48 := gA 6
  slot56 := gA 7
  slot296 := gC 21
  scratch := sc
  scratch_length := h
  tailRem := gC 20
  saved := ⟨gC 0, gC 1, gC 2, gC 3, gC 4, gC 5, gC 6, gC 7, gC 16, gC 17, gC 18, gC 19,
    gC 8, gC 9, gC 10, gC 11, gC 12, gC 13, gC 14, gC 15⟩

theorem pp_stack_eq (a : BitVec 64) (gA gC : Nat → BitVec 64) (sc : List (BitVec 8))
    (h : sc.length = 64) :
    (a ↦ₛ (Stage2.u64Bytes 8 gA ++ sc ++ Stage2.u64Bytes 22 gC)) =
      Stage1.StackFrame (a + 304#64) (mkFrame gA gC sc h) := by
  rw [pointsToBytes_append, pointsToBytes_append, ← SimdJson.Pipeline.u64Buf_eq_bytes',
    ← SimdJson.Pipeline.u64Buf_eq_bytes']
  simp only [List.length_append, SimdJson.Pipeline.u64Bytes_length', h]
  unfold Stage1.StackFrame ringMem s1xStack frameSlots bytesAt mkFrame
  simp only [u64Buf, BitVec.add_sub_cancel, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceMul, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, sepConj_emp, Nat.zero_add]
  have e3 : ((3 : Fin 4) : Nat) = 3 := rfl
  rw [e3]
  ac_rfl

theorem pp_frame_of_bytes (sp : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 304) :
    ∃ f, ((sp - 304#64) ↦ₛ bs) = Stage1.StackFrame sp f := by
  have hA : (bs.take 64).length = 64 := by simp; omega
  have hS : ((bs.drop 64).take 64).length = 64 := by simp; omega
  have hC : (bs.drop 128).length = 8 * 22 := by simp; omega
  refine ⟨mkFrame (wordAt (bs.take 64)) (wordAt (bs.drop 128)) ((bs.drop 64).take 64) hS, ?_⟩
  have e := pp_stack_eq (sp - 304#64) (wordAt (bs.take 64)) (wordAt (bs.drop 128))
    ((bs.drop 64).take 64) hS
  rw [BitVec.sub_add_cancel, pp_u64Bytes_wordAt 8 _ (by omega),
    pp_u64Bytes_wordAt 22 _ hC] at e
  rw [← e]
  congr 1
  rw [List.append_assoc, show 128 = 64 + 64 from rfl, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

theorem pp_bytes_of_frame (sp : BitVec 64) (f : Stage1.Frame) :
    ∃ bs : List (BitVec 8), bs.length = 304 ∧ Stage1.StackFrame sp f = ((sp - 304#64) ↦ₛ bs) := by
  let gA : Nat → BitVec 64 := fun j =>
    [f.ring 0, f.ring 1, f.ring 2, f.ring 3, f.slot32, f.slot40, f.slot48, f.slot56].getD j 0
  let gC : Nat → BitVec 64 := fun j =>
    [f.saved.x19, f.saved.x20, f.saved.x21, f.saved.x22, f.saved.x23, f.saved.x24, f.saved.x25,
     f.saved.x26, f.saved.d8, f.saved.d9, f.saved.d10, f.saved.d11, f.saved.d12, f.saved.d13,
     f.saved.d14, f.saved.d15, f.saved.x27, f.saved.x28, f.saved.x29, f.saved.x30, f.tailRem,
     f.slot296].getD j 0
  have e : Stage1.StackFrame sp f =
      Stage1.StackFrame sp (mkFrame gA gC f.scratch f.scratch_length) := by
    rfl
  refine ⟨Stage2.u64Bytes 8 gA ++ f.scratch ++ Stage2.u64Bytes 22 gC, ?_, ?_⟩
  · simp [SimdJson.Pipeline.u64Bytes_length', f.scratch_length]
  · rw [e, pp_stack_eq, BitVec.sub_add_cancel]

end SimdJson.Exe.ParsePhase
