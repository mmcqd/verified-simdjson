import SimdJson.Proofs.StringSlow.Mem

/-!
# The escape loop: loads from the backslash bitmap

`bmWord c k` is word `k` of the bitmap region of `ReadOnlyMemory` (`bsBitmapWord` for a block,
`bitmapPad` for word `blockCount`); `load_bitmap` reads it for `k ≤ blockCount`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated

/-- Word `k` of the bitmap region. -/
def bmWord (c : Call) (k : Nat) : BitVec 64 :=
  if k < c.blockCount then SimdJson.Spec.bsBitmapWord c.input k else c.bitmapPad

theorem u64Bytes_getD (n : Nat) (f : Nat → BitVec 64) (i : Nat) (hi : i < 8 * n) :
    (u64Bytes n f).getD i 0#8 = (f (i / 8)).extractLsb' (8 * (i % 8)) 8 := by
  simp [u64Bytes, List.getD_eq_getElem?_getD, hi]

theorem readLE_u64Bytes (n : Nat) (f : Nat → BitVec 64) (k : Nat) (hk : k < n) :
    ByteSlice.readLE (u64Bytes n f) (8 * k) 8 = f k := by
  rw [← ByteSlice.pack64_eq_readLE_8]
  rw [u64Bytes_getD _ _ _ (by omega), u64Bytes_getD _ _ _ (by omega),
    u64Bytes_getD _ _ _ (by omega), u64Bytes_getD _ _ _ (by omega),
    u64Bytes_getD _ _ _ (by omega), u64Bytes_getD _ _ _ (by omega),
    u64Bytes_getD _ _ _ (by omega), u64Bytes_getD _ _ _ (by omega)]
  rw [show 8 * k / 8 = k by omega, show (8 * k + 1) / 8 = k by omega,
    show (8 * k + 2) / 8 = k by omega, show (8 * k + 3) / 8 = k by omega,
    show (8 * k + 4) / 8 = k by omega, show (8 * k + 5) / 8 = k by omega,
    show (8 * k + 6) / 8 = k by omega, show (8 * k + 7) / 8 = k by omega,
    show 8 * k % 8 = 0 by omega, show (8 * k + 1) % 8 = 1 by omega,
    show (8 * k + 2) % 8 = 2 by omega, show (8 * k + 3) % 8 = 3 by omega,
    show (8 * k + 4) % 8 = 4 by omega, show (8 * k + 5) % 8 = 5 by omega,
    show (8 * k + 6) % 8 = 6 by omega, show (8 * k + 7) % 8 = 7 by omega]
  generalize f k = w
  simp only [pack64]
  bv_decide

/-- **Bitmap word `k`** (`k ≤ blockCount`: the block words and the one word after them). -/
theorem load_bitmap (base : BitVec 64) (c : Call) (entry : State) (d : Data) (k : Nat)
    (hk : k < c.blockCount + 1) :
    SepLoad64 (c.bitmap + BitVec.ofNat 64 (8 * k)) (LiveMemory base c entry d) (bmWord c k) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.right (SepLoad64.right (SepLoad64.left ?_)))
  have h := SepLoad64.of_pointsToBytes_readLE_RO (a := c.bitmap + BitVec.ofNat 64 (8 * k))
    (P := (c.bitmap ↦ᵣ u64Bytes (c.blockCount + 1)
      (fun b => if b < c.blockCount then SimdJson.Spec.bsBitmapWord c.input b else c.bitmapPad)) ∗
        emp) (F := emp) (off := 8 * k) rfl (by simp; omega) rfl
  rw [readLE_u64Bytes _ _ _ hk, sepConj_emp] at h
  exact h

end SimdJson.Stage2
