import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Float.Tables

/-!
# The power-of-five table as the Eisel–Lemire routine reads it

`power_of_five_128[q]` (`-342 ≤ q ≤ 308`) is the 16-byte entry at table offset `8192 + 16 q`,
high word first: `ldr x10, [x15]` reads `powerOfFive128 q / 2^64`, `ldr x10, [x15, #8]` reads
`powerOfFive128 q % 2^64`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Format.Stage2Tables (powerOfFive128 byteAt tableBytes pairByte wordByte)

/-- Byte `k < 8` of `w`, as a byte of the 64-bit word `w`. -/
theorem wordByte_bv (w k : Nat) (hk : k < 8) :
    BitVec.ofNat 8 (wordByte w k) = (BitVec.ofNat 64 w).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, wordByte, Nat.shiftRight_eq_div_pow]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with h | h | h | h | h | h | h | h <;> subst h <;> simp <;> omega

theorem pack64_extract (x : BitVec 64) :
    pack64 (x.extractLsb' 0 8) (x.extractLsb' 8 8) (x.extractLsb' 16 8) (x.extractLsb' 24 8)
      (x.extractLsb' 32 8) (x.extractLsb' 40 8) (x.extractLsb' 48 8) (x.extractLsb' 56 8) = x := by
  unfold pack64; bv_decide

/-- The table byte at `2720 + 16 n + j` (`n < 651`, `j < 16`). -/
theorem byteAt_pow5 (n j : Nat) (hn : n < 651) (hj : j < 16) :
    byteAt (2720 + 16 * n + j) =
      pairByte (powerOfFive128 ((n : Int) - 342) / 2 ^ 64)
        (powerOfFive128 ((n : Int) - 342) % 2 ^ 64) j := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have h1 : (2720 + 16 * n + j - 2720) / 16 = n := by omega
  have h2 : (2720 + 16 * n + j - 2720) % 16 = j := by omega
  simp only [h1, h2]

theorem tableBytes_getD (i : Nat) (hi : i < Stage2Tables.size) :
    (tableBytes.map UInt8.toBitVec).getD i 0#8 = BitVec.ofNat 8 (byteAt i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, tableBytes, List.getElem?_map,
    List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rfl

/-- The word `w < 2^64` stored little-endian at table offset `off`. -/
theorem load_table_word (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off w : Nat)
    (hoff : off + 8 ≤ Stage2Tables.size)
    (hb : ∀ k, k < 8 → byteAt (off + k) = wordByte w k) :
    SepLoad64 (c.tables + BitVec.ofNat 64 off) (LiveMemory base c entry d) (BitVec.ofNat 64 w) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.right (SepLoad64.right (SepLoad64.right ?_)))
  have h := SepLoad64.of_pointsToBytesRO (a := c.tables + BitVec.ofNat 64 off)
    (P := (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := off) rfl (by simp [Stage2Tables.tableBytes]; omega) rfl
  rw [sepConj_emp] at h
  rw [tableBytes_getD _ (by omega), tableBytes_getD _ (by omega), tableBytes_getD _ (by omega),
    tableBytes_getD _ (by omega), tableBytes_getD _ (by omega), tableBytes_getD _ (by omega),
    tableBytes_getD _ (by omega), tableBytes_getD _ (by omega)] at h
  have e0 := hb 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega),
    hb 6 (by omega), hb 7 (by omega), wordByte_bv _ 0 (by omega), wordByte_bv _ 1 (by omega),
    wordByte_bv _ 2 (by omega), wordByte_bv _ 3 (by omega), wordByte_bv _ 4 (by omega),
    wordByte_bv _ 5 (by omega), wordByte_bv _ 6 (by omega), wordByte_bv _ 7 (by omega)] at h
  rw [pack64_extract] at h
  exact h

/-- The table address the routine computes for exponent `q`. -/
theorem pow5_addr (t : BitVec 64) (q : Int) (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    t + 8192#64 + (BitVec.ofInt 64 q <<< 4) =
      t + BitVec.ofNat 64 (2720 + 16 * (q + 342).toNat) := by
  rw [BitVec.add_assoc]; congr 1
  obtain ⟨n, hn⟩ : ∃ n : Nat, q = (n : Int) - 342 := ⟨(q + 342).toNat, by omega⟩
  subst hn
  have hn' : ((n : Int) - 342 + 342).toNat = n := by omega
  rw [hn']
  have hq : BitVec.ofInt 64 ((n : Int) - 342) = BitVec.ofNat 64 n - 342#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; simp; omega
  rw [hq]
  bv_omega

/-- **`ldr x10, [x15]`**: the high word of `power_of_five_128[q]`. -/
theorem load_pow5_hi (base : BitVec 64) (c : Call) (entry : State) (d : Data) (q : Int)
    (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    SepLoad64 (c.tables + 8192#64 + (BitVec.ofInt 64 q <<< 4)) (LiveMemory base c entry d)
      (BitVec.ofNat 64 (powerOfFive128 q / 2 ^ 64)) := by
  rw [pow5_addr _ q h1 h2]
  have hq : q = (((q + 342).toNat : Nat) : Int) - 342 := by omega
  refine load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega) ?_
  intro k hk
  rw [byteAt_pow5 _ k (by omega) (by omega), ← hq]
  unfold pairByte; simp only [hk, if_true]

/-- **`ldr x10, [x10, #8]`**: the low word of `power_of_five_128[q]`. -/
theorem load_pow5_lo (base : BitVec 64) (c : Call) (entry : State) (d : Data) (q : Int)
    (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    SepLoad64 (c.tables + 8192#64 + (BitVec.ofInt 64 q <<< 4) + 8#64) (LiveMemory base c entry d)
      (BitVec.ofNat 64 (powerOfFive128 q % 2 ^ 64)) := by
  rw [pow5_addr _ q h1 h2, BitVec.add_assoc]
  have ha : BitVec.ofNat 64 (2720 + 16 * (q + 342).toNat) + 8#64 =
      BitVec.ofNat 64 (2720 + 16 * (q + 342).toNat + 8) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [ha]
  have hq : q = (((q + 342).toNat : Nat) : Int) - 342 := by omega
  refine load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega) ?_
  intro k hk
  rw [show 2720 + 16 * (q + 342).toNat + 8 + k = 2720 + 16 * (q + 342).toNat + (8 + k) by omega,
    byteAt_pow5 _ _ (by omega) (by omega), ← hq]
  unfold pairByte; rw [if_neg (by omega), show 8 + k - 8 = k by omega]

end SimdJson.Stage2
