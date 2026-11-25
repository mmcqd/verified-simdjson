import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.NeonSteps
import SimdJson.Proofs.Stage1Consts

/-!
# Byte-array and 16-byte-chunk vocabulary shared by the tail-copy and block-load proofs

Split out of `TailCopyAsm.lean` (same namespace, so `open SimdJson.Proofs.TailCopyAsm (...)`
keeps working) so that files that only need `bytesAt` / `blockChunk` / `pack128` do not have to
import the tail-copy machine-code proofs.
-/

namespace SimdJson.Proofs.TailCopyAsm

open Arm64 ProofLib
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts

/-! ## Byte-array vocabulary -/

/-- Contiguous byte array `bs` at `addr` (ProofLib's `↦ₛ`, i.e. one `↦₈` cell per byte). -/
abbrev bytesAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp := addr ↦ₛ bs

theorem bytesAt_focus (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (h : i < bs.length) :
    bytesAt p bs =
      (bytesAt p (bs.take i) ∗ ((p + BitVec.ofNat 64 i) ↦₈ bs.getD i 0#8) ∗
        bytesAt (p + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) := by
  have e : bs = bs.take i ++ (bs.getD i 0#8 :: bs.drop (i + 1)) := by
    rw [← List.drop_eq_getD_cons bs i 0#8 h, List.take_append_drop]
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, List.length_take_of_le (Nat.le_of_lt h), pointsToBytes_cons_off]

theorem bytesAt_set (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (v : BitVec 8)
    (h : i < bs.length) :
    (bytesAt p (bs.take i) ∗ ((p + BitVec.ofNat 64 i) ↦₈ v) ∗
        bytesAt (p + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) = bytesAt p (bs.set i v) := by
  unfold bytesAt
  rw [List.set_eq_take_cons_drop bs i v h, pointsToBytes_append,
    List.length_take_of_le (Nat.le_of_lt h), pointsToBytes_cons_off]

theorem copy_set_step (tail old : List (BitVec 8)) (i : Nat)
    (h1 : i < tail.length) (h2 : i < old.length) :
    (tail.take i ++ old.drop i).set i (tail.getD i 0#8) =
      tail.take (i + 1) ++ old.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt h1), Nat.sub_self]
  rw [List.drop_eq_getD_cons old i 0#8 h2, List.set_cons_zero,
    List.take_succ_eq_take_append_getD tail i 0#8 h1, List.append_assoc]
  rfl

/-! ## 16-byte chunks as little-endian `BitVec 128` -/

/-- Little-endian packing of 16 bytes into a `BitVec 128` (byte 0 is least significant);
    `0` on lists of any other length. -/
def pack128 : List (BitVec 8) → BitVec 128
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 : BitVec 64) ++
      (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64)
  | _ => 0#128

/-- The 64-byte tail block: `tail` followed by ASCII-space (`0x20`) padding. -/
def padBlock (tail : List (BitVec 8)) : List (BitVec 8) :=
  tail ++ List.replicate (64 - tail.length) 0x20#8

/-- 128-bit little-endian word `k` (`k = 0..3`) of a 64-byte block. -/
def blockChunk (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  pack128 ((bs.drop (16 * k)).take 16)

theorem padBlock_length (tail : List (BitVec 8)) (h : tail.length ≤ 64) :
    (padBlock tail).length = 64 := by
  simp [padBlock]; omega

theorem lane8_pack128 (l : List (BitVec 8)) (h : l.length = 16) (i : Fin 16) :
    lane8 (pack128 l) i = l[i.val]'(by omega) := by
  match l, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    rcases i with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
        k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;>
      simp only [lane8, pack128, List.getElem_cons_zero, List.getElem_cons_succ,
        Nat.reduceMul] <;>
      bv_decide

/-- Byte lane `i` of chunk `c` of a 64-byte block is byte `16 * c + i`. -/
theorem lane8_blockChunk (bs : List (BitVec 8)) (h : bs.length = 64) (c : Nat) (hc : c < 4)
    (i : Fin 16) : lane8 (blockChunk bs c) i = bs[16 * c + i.val]'(by omega) := by
  have hl : ((bs.drop (16 * c)).take 16).length = 16 := by simp; omega
  rw [blockChunk, lane8_pack128 _ hl]
  simp

/-- Four 128-bit chunks of a 64-byte list `bs` form `RawBlockVecs bytes` whenever `bs` agrees
    with `bytes` byte-for-byte. -/
theorem rawBlockVecs_of_chunks {bytes : Fin 64 → UInt8} {bs : List (BitVec 8)}
    {q0 q1 q2 q3 : BitVec 128} (hlen : bs.length = 64)
    (hb : ∀ j (hj : j < 64), bs[j]'(by omega) = (bytes ⟨j, hj⟩).toBitVec)
    (h0 : q0 = blockChunk bs 0) (h1 : q1 = blockChunk bs 1)
    (h2 : q2 = blockChunk bs 2) (h3 : q3 = blockChunk bs 3) :
    RawBlockVecs bytes q0 q1 q2 q3 where
  b0 i := by rw [h0, lane8_blockChunk bs hlen 0 (by omega)]; simpa using hb i.val (by omega)
  b1 i := by rw [h1, lane8_blockChunk bs hlen 1 (by omega)]; simpa using hb (16 + i.val) (by omega)
  b2 i := by rw [h2, lane8_blockChunk bs hlen 2 (by omega)]; simpa using hb (32 + i.val) (by omega)
  b3 i := by rw [h3, lane8_blockChunk bs hlen 3 (by omega)]; simpa using hb (48 + i.val) (by omega)

theorem bytesAt_16_eq (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesAt p bs = (p ↦₁₂₈ pack128 bs) := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    unfold bytesAt
    conv =>
      lhs
      rw [show ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :
          List (BitVec 8)) = [b0, b1, b2, b3, b4, b5, b6, b7] ++
            [b8, b9, b10, b11, b12, b13, b14, b15] from rfl,
        pointsToBytes_append, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
    exact pointsTo64_pair p _ _

theorem bytesAt_64_eq (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 64) :
    bytesAt p bs =
      ((p ↦₁₂₈ blockChunk bs 0) ∗ ((p + 16#64) ↦₁₂₈ blockChunk bs 1) ∗
        ((p + 32#64) ↦₁₂₈ blockChunk bs 2) ∗ ((p + 48#64) ↦₁₂₈ blockChunk bs 3)) := by
  have e : bs = (bs.drop (16 * 0)).take 16 ++ ((bs.drop (16 * 1)).take 16 ++
      ((bs.drop (16 * 2)).take 16 ++ (bs.drop (16 * 3)).take 16)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_append, List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop]
      repeat' split
      all_goals first | (congr 1; omega) | omega
  have l : ∀ k, k ≤ 3 → ((bs.drop (16 * k)).take 16).length = 16 := by
    intro k hk; simp; omega
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append, l 0 (by omega),
    l 1 (by omega), l 2 (by omega)]
  have a2 : p + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = p + 32#64 := by bv_omega
  have a3 : p + 32#64 + BitVec.ofNat 64 16 = p + 48#64 := by bv_omega
  rw [a2, a3]
  change (bytesAt p _ ∗ bytesAt (p + 16#64) _ ∗ bytesAt (p + 32#64) _ ∗ bytesAt (p + 48#64) _) = _
  rw [bytesAt_16_eq _ _ (l 0 (by omega)), bytesAt_16_eq _ _ (l 1 (by omega)),
    bytesAt_16_eq _ _ (l 2 (by omega)), bytesAt_16_eq _ _ (l 3 (by omega))]
  rfl

end SimdJson.Proofs.TailCopyAsm
