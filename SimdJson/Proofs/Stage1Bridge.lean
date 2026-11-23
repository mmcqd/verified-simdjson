import SimdJson.Proofs.Stage1Compose
import SimdJson.Proofs.TailCopyAsm

/-!
# Bridging the Input Buffer in Memory to the Block Model

The machine sees the input as a byte list in memory (`bytesAt buf (inputBytes input)`); the
pure model `Stage1Compose.stage1Blocks` sees it as `blockBytes input n : Fin 64 → UInt8`.
These lemmas identify the two views, for full blocks and for the space-padded tail block.
-/

namespace SimdJson.Proofs.Stage1Bridge

open SimdJson.Proofs.Stage1Compose
open SimdJson.Proofs.TailCopyAsm (padBlock)

/-- The input buffer as the byte list held in memory. -/
def inputBytes (input : ByteArray) : List (BitVec 8) := input.data.toList.map UInt8.toBitVec

theorem inputBytes_length (input : ByteArray) : (inputBytes input).length = input.size := by
  unfold inputBytes
  rw [List.length_map, Array.length_toList]
  rfl

theorem inputBytes_getElem (input : ByteArray) (j : Nat) (h : j < (inputBytes input).length) :
    (inputBytes input)[j] = (input.get! j).toBitVec := by
  have hj : j < input.data.size := by
    rw [inputBytes_length] at h
    exact h
  simp only [inputBytes, List.getElem_map, Array.getElem_toList]
  show _ = (input.data[j]!).toBitVec
  rw [getElem!_pos input.data j hj]

/-- The 64 bytes of full block `n`, as stored in memory. -/
def fullBlock (input : ByteArray) (n : Nat) : List (BitVec 8) :=
  ((inputBytes input).drop (64 * n)).take 64

theorem fullBlock_length (input : ByteArray) (n : Nat) (h : 64 * (n + 1) ≤ input.size) :
    (fullBlock input n).length = 64 := by
  simp [fullBlock, inputBytes_length]; omega

theorem fullBlock_getElem (input : ByteArray) (n : Nat) (h : 64 * (n + 1) ≤ input.size)
    (j : Nat) (hj : j < 64) :
    (fullBlock input n)[j]'(by rw [fullBlock_length input n h]; exact hj) =
      (blockBytes input n ⟨j, hj⟩).toBitVec := by
  have hlt : 64 * n + j < input.size := by omega
  simp [fullBlock, blockBytes, paddedGet, hlt, inputBytes_getElem]

/-- The `input.size % 64` trailing bytes after `n` full blocks, as stored in memory. -/
def tailBytes (input : ByteArray) (n : Nat) : List (BitVec 8) :=
  (inputBytes input).drop (64 * n)

theorem tailBytes_length (input : ByteArray) (n : Nat) :
    (tailBytes input n).length = input.size - 64 * n := by
  simp [tailBytes, inputBytes_length]

theorem padBlock_tail_getElem (input : ByteArray) (n : Nat) (hn : 64 * n ≤ input.size)
    (h : input.size < 64 * (n + 1)) (j : Nat) (hj : j < 64) :
    (padBlock (tailBytes input n))[j]'(by
        simp [padBlock, tailBytes, inputBytes_length]; omega) =
      (blockBytes input n ⟨j, hj⟩).toBitVec := by
  by_cases hlt : 64 * n + j < input.size
  · have hj' : j < (tailBytes input n).length := by rw [tailBytes_length]; omega
    have h1 : (padBlock (tailBytes input n))[j]'(by
        simp [padBlock, tailBytes, inputBytes_length]; omega) = (tailBytes input n)[j] := by
      unfold padBlock
      exact List.getElem_append_left hj'
    rw [h1]
    simp only [tailBytes, List.getElem_drop, inputBytes_getElem]
    simp [blockBytes, paddedGet, hlt]
  · have hj' : (tailBytes input n).length ≤ j := by rw [tailBytes_length]; omega
    simp [padBlock, List.getElem_append_right hj', blockBytes, paddedGet, hlt]

end SimdJson.Proofs.Stage1Bridge
