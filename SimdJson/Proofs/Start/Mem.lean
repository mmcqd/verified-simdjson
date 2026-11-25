import SimdJson.Proofs.Start.Sentinel
import SimdJson.Proofs.Start.Mask
import SimdJson.Proofs.Start.Jump
import SimdJson.Proofs.Start.Stack

/-!
# Stage 2 entry: the memory shapes the prologue stretches work on

Conversions between the pieces of `WritableMemory` / `LiveMemory` and the explicit cells the
stretches store into: the 8 sentinel index entries, the mask block, the jump tables.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf u32Bytes)
open SimdJson.Proofs.NeonSteps (splat8)

theorem st_u32Bytes_add (n m : Nat) (f : Nat → BitVec 32) :
    u32Bytes (n + m) f = u32Bytes n f ++ u32Bytes m (fun j => f (n + j)) := by
  unfold u32Bytes
  rw [show 4 * (n + m) = 4 * n + 4 * m by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show (4 * n + i) / 4 = n + i / 4 by omega, show (4 * n + i) % 4 = i % 4 by omega]

theorem st_u32Bytes_one (g : Nat → BitVec 32) : u32Bytes 1 g = unpack32 (g 0) := by
  simp [u32Bytes, unpack32, List.range_succ]

theorem st_u32_cells8 (a : BitVec 64) (g : Nat → BitVec 32) :
    (a ↦ₛ u32Bytes 8 g) = st_cells8 a g := by
  have hs : ∀ (m : Nat) (g : Nat → BitVec 32),
      u32Bytes (m + 1) g = unpack32 (g 0) ++ u32Bytes m (fun j => g (j + 1)) := by
    intro m g
    rw [Nat.add_comm, st_u32Bytes_add, st_u32Bytes_one]
    congr 1; congr 1; funext j; rw [Nat.add_comm]
  simp only [hs, pointsToBytes_append, unpack32_length, ← pointsTo32_eq_pointsToBytes]
  simp only [Nat.mul_zero, u32Bytes, List.range_zero, List.map_nil, pointsToBytes_nil, sepConj_emp,
    st_cells8, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Nat.reduceAdd,
    Nat.zero_add, Nat.reduceMul]

theorem st_idx_split (c : Call) (f : Nat → BitVec 32) :
    u32Buf c.idx (c.indices.size + 8) f =
      u32Buf c.idx c.indices.size f ∗
        st_cells8 (c.idx + (BitVec.ofNat 64 c.indices.size <<< 2)) (fun j => f (c.indices.size + j)) := by
  unfold u32Buf
  rw [st_u32Bytes_add, pointsToBytes_append, SimdJson.Proofs.FlattenAsm.u32Bytes_length,
    st_u32_cells8]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem st_idx_final (c : Call) (idxData : Nat → BitVec 32) (hhold : HoldsIndices idxData c.indices)
    (hn : 0 < c.indices.size) :
    u32Buf c.idx c.indices.size idxData ∗
        st_cells8 (c.idx + (BitVec.ofNat 64 c.indices.size <<< 2)) (fun _ => idxData 0) =
      u32Buf c.idx (c.indices.size + 8) (idxFinal c) := by
  rw [st_idx_split]
  have h1 : u32Buf c.idx c.indices.size idxData = u32Buf c.idx c.indices.size (idxFinal c) := by
    unfold u32Buf u32Bytes
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i / 4 < c.indices.size := by simp at hi; omega
    rw [hhold _ hi']
    simp [idxFinal, hi']
  have h2 : (fun _ : Nat => idxData 0) = (fun j => idxFinal c (c.indices.size + j)) := by
    funext j
    rw [hhold 0 hn]
    simp only [idxFinal, if_neg (show ¬ (c.indices.size + j < c.indices.size) by omega),
      Array.getD, dif_pos hn]
    rfl
  rw [h1, h2]

/-- The mask block as four 16-byte cells. -/
theorem st_mask_cells (fp : BitVec 64) (f : Nat → BitVec 64) :
    u64Buf (fp + 368#64) 8 f =
      st_maskCells fp (f 1 ++ f 0) (f 3 ++ f 2) (f 5 ++ f 4) (f 7 ++ f 6) := by
  simp only [u64Buf, sepConj_emp, st_maskCells, ← pointsTo64_pair, BitVec.add_assoc,
    BitVec.reduceAdd, sepConj_assoc]

theorem st_mask_final (fp : BitVec 64) :
    st_maskCells fp 0#128 0#128 (splat8 0x20#8) (splat8 0x20#8) =
      ((fp + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8)) := by
  rw [← st_maskW_bytes, ← u64Buf_eq_bytes, st_mask_cells]
  have e0 : st_maskW 1 ++ st_maskW 0 = 0#128 := by decide
  have e1 : st_maskW 3 ++ st_maskW 2 = 0#128 := by decide
  have e2 : st_maskW 5 ++ st_maskW 4 = splat8 0x20#8 := by decide
  have e3 : st_maskW 7 ++ st_maskW 6 = splat8 0x20#8 := by decide
  rw [e0, e1, e2, e3]

/-- The two jump tables as cells. -/
theorem st_tab_cells (fp : BitVec 64) (f g : Nat → BitVec 64) :
    u64Buf fp 9 f ∗ u64Buf (fp + 128#64) 9 g = st_tab fp f g := by
  simp only [u64Buf, sepConj_emp, st_tab, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

end SimdJson.Stage2
