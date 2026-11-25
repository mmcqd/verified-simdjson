import Std.Tactic.BVDecide
import ProofLib.GenDecodes
import ProofLib.SepLogic.WP
import ProofLib.SepLogic.SliceArray
import ProofLib.SepLogic.SymBlock.Tactic
import SimdJson.Spec.Stage1
import SimdJson.Generated.Stage1Code
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Math

/-!
# Mode 2 Stage 1B: SWAR Popcount Dispatch + Bidirectional 8-bit CTZ/CLZ Flattener

Verifies the Mode 2 (`utf8_nobs`) Stage 1B machine code in `asm/stage1.S` (`0x78c..0x878`):

1. `utf8_stage1b_dispatch_spec` (`0x78c → utf8_flatten_gt8 / 0x7c0`):
   9-op scalar SWAR per-byte popcount (`swarBytePopcnt`), 1-op `mul` horizontal sum into the
   top byte (`x15 = popcnt(mask)`), and unsigned `cmp x15, #8; b.hi .Lutf8_flatten_gt8`.
2. `utf8_flatten_le8_spec` (`0x7c0 → utf8_nobs_done`):
   Branchless bidirectional 8-bit flattener for `popcnt(mask) ≤ 8`: 4 high-end extractions
   from `rbit mask` written backwards from `out + 4 * (written + max cnt 4)`, followed by
   4 low-end extractions from `mask` written forwards at `out + 4 * written`, then
   `x2 := out + 4 * (written + cnt)`.
-/

namespace SimdJson.Proofs.Bidir8Asm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x7fc → 0x8e8]

/-! ## Part 1: SWAR Popcount Horizontal Sum -/

private theorem packBytes8_eq_append (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    packBytes8 c0 c1 c2 c3 c4 c5 c6 c7 =
      (((((((c7 ++ c6) ++ c5) ++ c4) ++ c3) ++ c2) ++ c1) ++ c0) := by
  dsimp only [packBytes8]
  bv_decide

private theorem nat_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
    (a <<< 8 ||| b) = a * 256 + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb, Nat.shiftLeft_eq]

private theorem packBytes8_toNat (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7).toNat =
      c0.toNat +
      c1.toNat * 256 +
      c2.toNat * 65536 +
      c3.toNat * 16777216 +
      c4.toNat * 4294967296 +
      c5.toNat * 1099511627776 +
      c6.toNat * 281474976710656 +
      c7.toNat * 72057594037927936 := by
  rw [packBytes8_eq_append]
  have h0 := c0.isLt; have h1 := c1.isLt; have h2 := c2.isLt; have h3 := c3.isLt
  have h4 := c4.isLt; have h5 := c5.isLt; have h6 := c6.isLt; have h7 := c7.isLt
  simp only [BitVec.toNat_append, nat_shift8_or_eq_add _ _ h0, nat_shift8_or_eq_add _ _ h1,
    nat_shift8_or_eq_add _ _ h2, nat_shift8_or_eq_add _ _ h3, nat_shift8_or_eq_add _ _ h4,
    nat_shift8_or_eq_add _ _ h5, nat_shift8_or_eq_add _ _ h6]
  omega

private theorem mul_0101_nat (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) :
    (c0 + c1 * 256 + c2 * 65536 + c3 * 16777216 + c4 * 4294967296 +
      c5 * 1099511627776 + c6 * 281474976710656 + c7 * 72057594037927936) *
      72340172838076673 =
    (c0 +
      (c0 + c1) * 256 +
      (c0 + c1 + c2) * 65536 +
      (c0 + c1 + c2 + c3) * 16777216 +
      (c0 + c1 + c2 + c3 + c4) * 4294967296 +
      (c0 + c1 + c2 + c3 + c4 + c5) * 1099511627776 +
      (c0 + c1 + c2 + c3 + c4 + c5 + c6) * 281474976710656 +
      (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) * 72057594037927936) +
    18446744073709551616 *
      ((c1 + c2 + c3 + c4 + c5 + c6 + c7) +
       (c2 + c3 + c4 + c5 + c6 + c7) * 256 +
       (c3 + c4 + c5 + c6 + c7) * 65536 +
       (c4 + c5 + c6 + c7) * 16777216 +
       (c5 + c6 + c7) * 4294967296 +
       (c6 + c7) * 1099511627776 +
       c7 * 281474976710656) := by
  omega

/-- Length of `bitsOfU64 mask` equals the sum of the 8 per-byte popcounts. -/
theorem bitsOfU64_length_eq_sum_bytes (mask : BitVec 64) :
    (bitsOfU64 mask).length =
      bytePopcnt (getByte8 mask 0) + bytePopcnt (getByte8 mask 1) +
      bytePopcnt (getByte8 mask 2) + bytePopcnt (getByte8 mask 3) +
      bytePopcnt (getByte8 mask 4) + bytePopcnt (getByte8 mask 5) +
      bytePopcnt (getByte8 mask 6) + bytePopcnt (getByte8 mask 7) := by
  rw [bitsOfU64_eq_flatMap_bytes]
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_map, bytePopcnt]
  omega

theorem bitsOfU64_length_le_64 (mask : BitVec 64) : (bitsOfU64 mask).length ≤ 64 := by
  unfold bitsOfU64
  calc ((List.range 64).filter (fun i => mask.getLsbD i)).length
      ≤ (List.range 64).length := List.length_filter_le _ _
    _ = 64 := by simp

private theorem mul_lsr56_nat (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (b0 : c0 ≤ 8) (b1 : c1 ≤ 8) (b2 : c2 ≤ 8) (b3 : c3 ≤ 8)
    (b4 : c4 ≤ 8) (b5 : c5 ≤ 8) (b6 : c6 ≤ 8) (b7 : c7 ≤ 8) :
    ((c0 + c1 * 256 + c2 * 65536 + c3 * 16777216 + c4 * 4294967296 +
      c5 * 1099511627776 + c6 * 281474976710656 + c7 * 72057594037927936) *
      72340172838076673 % 18446744073709551616) / 72057594037927936 =
    c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  rw [mul_0101_nat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem packBytes8_ofNat_toNat (c0 c1 c2 c3 c4 c5 c6 c7 : Nat)
    (b0 : c0 ≤ 8) (b1 : c1 ≤ 8) (b2 : c2 ≤ 8) (b3 : c3 ≤ 8)
    (b4 : c4 ≤ 8) (b5 : c5 ≤ 8) (b6 : c6 ≤ 8) (b7 : c7 ≤ 8) :
    (packBytes8 (BitVec.ofNat 8 c0) (BitVec.ofNat 8 c1) (BitVec.ofNat 8 c2) (BitVec.ofNat 8 c3)
      (BitVec.ofNat 8 c4) (BitVec.ofNat 8 c5) (BitVec.ofNat 8 c6) (BitVec.ofNat 8 c7)).toNat =
    c0 + c1 * 256 + c2 * 65536 + c3 * 16777216 + c4 * 4294967296 +
      c5 * 1099511627776 + c6 * 281474976710656 + c7 * 72057594037927936 := by
  rw [packBytes8_toNat]
  simp only [BitVec.toNat_ofNat]
  have e : ∀ c : Nat, c ≤ 8 → c % 2 ^ 8 = c := fun c hc => Nat.mod_eq_of_lt (by
    have : (2 : Nat) ^ 8 = 256 := rfl
    omega)
  rw [e c0 b0, e c1 b1, e c2 b2, e c3 b3, e c4 b4, e c5 b5, e c6 b6, e c7 b7]

/-- Multiplying `swarBytePopcnt mask` by `0x0101010101010101` and shifting right by 56
    yields the exact total popcount `(bitsOfU64 mask).length` as a `BitVec 64`. -/
theorem swarBytePopcnt_mul_lsr56 (mask : BitVec 64) :
    (swarBytePopcnt mask * 0x0101010101010101#64) >>> 56 =
      BitVec.ofNat 64 (bitsOfU64 mask).length := by
  rw [swarBytePopcnt_eq_packBytes8, bitsOfU64_length_eq_sum_bytes]
  have b0 := bytePopcnt_le_8 (getByte8 mask 0)
  have b1 := bytePopcnt_le_8 (getByte8 mask 1)
  have b2 := bytePopcnt_le_8 (getByte8 mask 2)
  have b3 := bytePopcnt_le_8 (getByte8 mask 3)
  have b4 := bytePopcnt_le_8 (getByte8 mask 4)
  have b5 := bytePopcnt_le_8 (getByte8 mask 5)
  have b6 := bytePopcnt_le_8 (getByte8 mask 6)
  have b7 := bytePopcnt_le_8 (getByte8 mask 7)
  generalize bytePopcnt (getByte8 mask 0) = c0 at *
  generalize bytePopcnt (getByte8 mask 1) = c1 at *
  generalize bytePopcnt (getByte8 mask 2) = c2 at *
  generalize bytePopcnt (getByte8 mask 3) = c3 at *
  generalize bytePopcnt (getByte8 mask 4) = c4 at *
  generalize bytePopcnt (getByte8 mask 5) = c5 at *
  generalize bytePopcnt (getByte8 mask 6) = c6 at *
  generalize bytePopcnt (getByte8 mask 7) = c7 at *
  apply BitVec.eq_of_toNat_eq
  have hconst : (0x0101010101010101#64).toNat = 72340172838076673 := rfl
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h256 : (2 : Nat) ^ 56 = 72057594037927936 := rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h256, BitVec.toNat_mul, hconst, h264,
    packBytes8_ofNat_toNat c0 c1 c2 c3 c4 c5 c6 c7 b0 b1 b2 b3 b4 b5 b6 b7,
    mul_lsr56_nat c0 c1 c2 c3 c4 c5 c6 c7 b0 b1 b2 b3 b4 b5 b6 b7, BitVec.toNat_ofNat, h264]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-! ## Part 2: Pure Bitvector Lemmas for Bidirectional CTZ/CLZ Extraction -/

/-- Bit `j` of `reverseBits bv` is bit `63 - j` of `bv`. -/
theorem getLsbD_reverseBits (bv : BitVec 64) (j : Nat) (hj : j < 64) :
    (reverseBits bv).getLsbD j = bv.getLsbD (63 - j) := by
  rw [ProofLib.reverseBits_eq_reverse, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [hj]

/-- Reversing the bits of `mask` reverses and complements `bitsOfU64 mask`. -/
theorem bitsOfU64_reverseBits (mask : BitVec 64) :
    bitsOfU64 (reverseBits mask) = (bitsOfU64 mask).reverse.map (63 - ·) := by
  unfold bitsOfU64
  have hrange : List.range 64 = (List.range 64).reverse.map (63 - ·) := by decide
  conv => lhs; rw [hrange]
  rw [List.filter_map, List.filter_reverse]
  congr 1; congr 1
  apply List.filter_congr
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  rw [getLsbD_reverseBits mask (63 - i) (by omega), show 63 - (63 - i) = i by omega]

/-- If `p < n` is the highest set bit of `bv : BitVec n`, then `countLeadingZeros bv = n - 1 - p`. -/
theorem countLeadingZeros_eq_of_msb {n : Nat} (bv : BitVec n) (p : Nat) (hp : p < n)
    (hset : bv.getLsbD p = true) (hhi : ∀ j, p < j → j < n → bv.getLsbD j = false) :
    countLeadingZeros bv = n - 1 - p := by
  unfold countLeadingZeros
  suffices ∀ k, p < k → k ≤ n → countLeadingZeros.loop bv k = n - 1 - p from
    this n hp (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hpk hkn
    unfold countLeadingZeros.loop
    by_cases hEq : k = p
    · subst hEq; simp [hset]
    · have hgt : p < k := by omega
      have hfl : bv.getLsbD k = false := hhi k hgt (by omega)
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact ih hgt (by omega)

/-- Structural properties of the head of `bitsOfU64 x`. -/
theorem bitsOfU64_cons_props (x : BitVec 64) (p : Nat) (rest : List Nat)
    (h : bitsOfU64 x = p :: rest) :
    p < 64 ∧ x.getLsbD p = true ∧
    (∀ j, j < p → x.getLsbD j = false) ∧
    (∀ r ∈ rest, p < r) := by
  have hp_mem : p ∈ bitsOfU64 x := by rw [h]; simp
  unfold bitsOfU64 at hp_mem
  rw [List.mem_filter, List.mem_range] at hp_mem
  have hpw : List.Pairwise (· < ·) (bitsOfU64 x) := by
    unfold bitsOfU64
    exact List.Pairwise.filter _ List.pairwise_lt_range
  rw [h, List.pairwise_cons] at hpw
  refine ⟨hp_mem.1, hp_mem.2, ?_, hpw.1⟩
  intro j hjp
  cases hxj : x.getLsbD j
  · rfl
  · exfalso
    have hj_mem : j ∈ bitsOfU64 x := by
      unfold bitsOfU64
      rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, hxj⟩
    rw [h, List.mem_cons] at hj_mem
    rcases hj_mem with rfl | hjr
    · omega
    · have := hpw.1 j hjr
      omega

private theorem testBit_eq_div_mod (m j : Nat) :
    m.testBit j = ((m / 2 ^ j) % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem mod_pow2_eq_zero_of_testBit_false (m : Nat) :
    ∀ k, (∀ j < k, m.testBit j = false) → m % 2 ^ k = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro h
    have hk := ih (fun j hj => h j (by omega))
    have hbit := h k (Nat.lt_succ_self k)
    rw [testBit_eq_div_mod, beq_eq_false_iff_ne] at hbit
    have hmod2 : (m / 2 ^ k) % 2 = 0 := by omega
    have hdiv : m = 2 ^ k * (m / 2 ^ k) := by
      have := Nat.div_add_mod m (2 ^ k)
      omega
    have hq : m / 2 ^ k = 2 * ((m / 2 ^ k) / 2) := by omega
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hdiv, hq, hpow]
    have : 2 ^ k * (2 * ((m / 2 ^ k) / 2)) = (2 ^ k * 2) * ((m / 2 ^ k) / 2) := by
      rw [Nat.mul_assoc]
    rw [this, Nat.mul_mod_right]

/-- Bit-by-bit formula for `x - 1#64` when `p` is the lowest set bit of `x`. -/
theorem getLsbD_sub_one (x : BitVec 64) (p : Nat) (hp : p < 64)
    (hset : x.getLsbD p = true) (hlo : ∀ j, j < p → x.getLsbD j = false)
    (j : Nat) (hj : j < 64) :
    (x - 1#64).getLsbD j =
      if j < p then true else if j = p then false else x.getLsbD j := by
  have hmod : x.toNat % 2 ^ p = 0 :=
    mod_pow2_eq_zero_of_testBit_false x.toNat p (fun i hi => by
      simpa [BitVec.getLsbD] using hlo i hi)
  have hbitp : (x.toNat / 2 ^ p) % 2 = 1 := by
    have := hset
    simp only [BitVec.getLsbD, testBit_eq_div_mod, beq_iff_eq] at this
    exact this
  have hpowp : 0 < 2 ^ p := Nat.two_pow_pos p
  have hpow1 : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
  generalize hq : x.toNat / 2 ^ p / 2 = q
  have hx_eq : x.toNat = 2 ^ (p + 1) * q + 2 ^ p := by
    have h1 : x.toNat = 2 ^ p * (x.toNat / 2 ^ p) := by
      have := Nat.div_add_mod x.toNat (2 ^ p); omega
    have h2 : x.toNat / 2 ^ p = 2 * q + 1 := by omega
    rw [h2, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← hpow1] at h1
    exact h1
  have hsub_toNat : (x - 1#64).toNat = 2 ^ (p + 1) * q + (2 ^ p - 1) := by
    have hxpos : 1 ≤ x.toNat := by omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hxpos))]
    simp only [BitVec.toNat_ofNat]
    omega
  have hb1 : 2 ^ p - 1 < 2 ^ (p + 1) := by omega
  have hb2 : 2 ^ p < 2 ^ (p + 1) := by omega
  have hxj : x.getLsbD j = (2 ^ (p + 1) * q + 2 ^ p).testBit j := by
    simp only [BitVec.getLsbD, hx_eq]
  simp only [BitVec.getLsbD] at hxj ⊢
  rw [hsub_toNat, hxj, Nat.testBit_two_pow_mul_add _ hb1, Nat.testBit_two_pow_mul_add _ hb2,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hjp : j < p
  · simp [hjp, show j < p + 1 by omega]
  · by_cases hjeq : j = p
    · subst hjeq; simp
    · by_cases hj1 : j < p + 1
      · omega
      · simp [hjp, hjeq, hj1]

/-- Clearing the lowest set bit drops the head of `bitsOfU64 x`. -/
theorem bitsOfU64_clear_lsb (x : BitVec 64) (p : Nat) (rest : List Nat)
    (h : bitsOfU64 x = p :: rest) :
    bitsOfU64 (x &&& (x - 1#64)) = rest := by
  obtain ⟨hp, hset, hlo, hrest⟩ := bitsOfU64_cons_props x p rest h
  have hbit : ∀ j < 64, (x &&& (x - 1#64)).getLsbD j = ((j != p) && x.getLsbD j) := by
    intro j hj
    rw [BitVec.getLsbD_and, getLsbD_sub_one x p hp hset hlo j hj]
    by_cases hlt : j < p
    · simp [hlt, hlo j hlt]
    · by_cases heq : j = p
      · subst heq; simp
      · have hne : (j != p) = true := bne_iff_ne.mpr heq
        simp [hlt, heq, hne]
  have hfilt : bitsOfU64 (x &&& (x - 1#64)) = (bitsOfU64 x).filter (fun j => j != p) := by
    unfold bitsOfU64
    rw [List.filter_filter]
    apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    rw [hbit j hj, Bool.and_comm]
  simp only [hfilt, h, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact List.filter_eq_self.mpr (fun r hr => bne_iff_ne.mpr (Nat.ne_of_gt (hrest r hr)))

/-- Low-end extraction step: `clz (rbit x) = p` when `bitsOfU64 x = p :: rest`. -/
theorem clz_rbit_of_cons (x : BitVec 64) (p : Nat) (rest : List Nat)
    (h : bitsOfU64 x = p :: rest) :
    countLeadingZeros (reverseBits x) = p := by
  obtain ⟨hp, hset, hlo, _⟩ := bitsOfU64_cons_props x p rest h
  have hclz := countLeadingZeros_eq_of_msb (reverseBits x) (63 - p) (by omega)
    (by rw [getLsbD_reverseBits x (63 - p) (by omega), show 63 - (63 - p) = p by omega]; exact hset)
    (fun j hgt hj => by
      rw [getLsbD_reverseBits x j hj]
      exact hlo (63 - j) (by omega))
  omega

/-- High-end extraction step: `clz (y &&& ~~~(y - 1)) = 63 - q` when `bitsOfU64 y = q :: rest`. -/
theorem clz_isolate_lsb_of_cons (y : BitVec 64) (q : Nat) (rest : List Nat)
    (h : bitsOfU64 y = q :: rest) :
    countLeadingZeros (y &&& ~~~(y - 1#64)) = 63 - q := by
  obtain ⟨hq, hset, hlo, _⟩ := bitsOfU64_cons_props y q rest h
  exact countLeadingZeros_eq_of_msb (y &&& ~~~(y - 1#64)) q hq
    (by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hq, Bool.true_and,
        getLsbD_sub_one y q hq hset hlo q hq]
      simp [hset])
    (fun j hgt hj => by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and,
        getLsbD_sub_one y q hq hset hlo j hj]
      have h1 : ¬ (j < q) := by omega
      have h2 : j ≠ q := by omega
      simp [h1, h2])

/-- Helper: `x` with bit cleared `k` times has `bitsOfU64` equal to `(bitsOfU64 x).drop k`. -/
def clearLsbN : Nat → BitVec 64 → BitVec 64
  | 0, x => x
  | k + 1, x => clearLsbN k (x &&& (x - 1#64))

theorem bitsOfU64_clearLsbN (k : Nat) (x : BitVec 64) :
    bitsOfU64 (clearLsbN k x) = (bitsOfU64 x).drop k := by
  induction k generalizing x with
  | zero => simp [clearLsbN]
  | succ k ih =>
    simp only [clearLsbN]
    rw [ih]
    cases hx : bitsOfU64 x with
    | nil =>
      have hx0 : x = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_zero]
        cases hxi : x.getLsbD i
        · rfl
        · exfalso
          have : i ∈ bitsOfU64 x := by
            unfold bitsOfU64; rw [List.mem_filter, List.mem_range]; exact ⟨hi, hxi⟩
          rw [hx] at this; simp at this
      subst hx0
      have h0 : (0#64 &&& (0#64 - 1#64)) = 0#64 := by decide
      rw [h0, hx]; simp
    | cons p rest =>
      rw [bitsOfU64_clear_lsb x p rest hx, List.drop_succ_cons]

/-- Extracting the `k`-th lowest set bit via `clz (rbit (clearLsbN k mask))`. -/
theorem clz_rbit_clearLsbN (mask : BitVec 64) (k : Nat) (hk : k < (bitsOfU64 mask).length) :
    countLeadingZeros (reverseBits (clearLsbN k mask)) = (bitsOfU64 mask)[k] := by
  have hdrop : bitsOfU64 (clearLsbN k mask) =
      (bitsOfU64 mask)[k] :: (bitsOfU64 mask).drop (k + 1) := by
    rw [bitsOfU64_clearLsbN, List.drop_eq_getElem_cons hk]
  exact clz_rbit_of_cons _ _ _ hdrop

/-- Extracting the `j`-th highest set bit via `clz (y_j &&& ~~~(y_j - 1))` where
    `y_j = clearLsbN j (reverseBits mask)`. -/
theorem clz_isolate_clearLsbN_rbit (mask : BitVec 64) (j : Nat)
    (hj : j < (bitsOfU64 mask).length) :
    countLeadingZeros (clearLsbN j (reverseBits mask) &&&
      ~~~(clearLsbN j (reverseBits mask) - 1#64)) =
      (bitsOfU64 mask)[(bitsOfU64 mask).length - 1 - j]'(by omega) := by
  have hrev := bitsOfU64_reverseBits mask
  have hlen : ((bitsOfU64 mask).reverse.map (63 - ·)).length = (bitsOfU64 mask).length := by
    simp
  have hj' : j < (bitsOfU64 (reverseBits mask)).length := by rw [hrev, hlen]; exact hj
  have hdrop : bitsOfU64 (clearLsbN j (reverseBits mask)) =
      (bitsOfU64 (reverseBits mask))[j] :: (bitsOfU64 (reverseBits mask)).drop (j + 1) := by
    rw [bitsOfU64_clearLsbN, List.drop_eq_getElem_cons hj']
  rw [clz_isolate_lsb_of_cons _ _ _ hdrop]
  have helem : (bitsOfU64 (reverseBits mask))[j] =
      63 - (bitsOfU64 mask)[(bitsOfU64 mask).length - 1 - j]'(by omega) := by
    simp only [hrev, List.getElem_map, List.getElem_reverse]
  rw [helem]
  have hlt64 : (bitsOfU64 mask)[(bitsOfU64 mask).length - 1 - j]'(by omega) < 64 := by
    have hmem : (bitsOfU64 mask)[(bitsOfU64 mask).length - 1 - j]'(by omega) ∈ bitsOfU64 mask :=
      List.getElem_mem _
    unfold bitsOfU64 at hmem
    rw [List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  omega

/-! ## Part 3: Output-Buffer Predicate and `STP w, w` Step Rule -/

/-- Little-endian byte image of the `n` 32-bit words `f 0, …, f (n - 1)`.
    (Definitionally identical to `FlattenAsm.u32Bytes`.) -/
def u32Bytes (n : Nat) (f : Nat → BitVec 32) : List (BitVec 8) :=
  (List.range (4 * n)).map (fun i => (f (i / 4)).extractLsb' (8 * (i % 4)) 8)

@[simp] theorem u32Bytes_length (n : Nat) (f : Nat → BitVec 32) :
    (u32Bytes n f).length = 4 * n := by
  simp [u32Bytes]

theorem u32Bytes_getElem? (n : Nat) (f : Nat → BitVec 32) (i : Nat) :
    (u32Bytes n f)[i]? =
      if i < 4 * n then some ((f (i / 4)).extractLsb' (8 * (i % 4)) 8) else none := by
  unfold u32Bytes
  by_cases h : i < 4 * n <;> simp [h]

/-- Writable output buffer of `cap` 32-bit cells `arr 0, …, arr (cap - 1)` at `outBase`.
    (Definitionally identical to `FlattenAsm.u32Buf`.) -/
def u32Buf (outBase : BitVec 64) (cap : Nat) (arr : Nat → BitVec 32) : SepProp :=
  outBase ↦ₛ u32Bytes cap arr

/-- Overwrite two adjacent 32-bit cells `idx` and `idx + 1` with `v0` and `v1`. -/
def setPair (f : Nat → BitVec 32) (idx : Nat) (v0 v1 : BitVec 32) : Nat → BitVec 32 :=
  fun i => if i = idx then v0 else if i = idx + 1 then v1 else f i

private theorem write_getElem? (buf src : List (BitVec 8)) (off k : Nat)
    (h : off + src.length ≤ buf.length) :
    (ByteSlice.write buf off src)[k]? =
      if k < off then buf[k]? else if k < off + src.length then src[k - off]? else buf[k]? := by
  unfold ByteSlice.write
  have hlt : (buf.take off).length = off := by simp [List.length_take]; omega
  by_cases h1 : k < off
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < off + src.length
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [hlt]; omega), List.getElem?_append_right (by omega), hlt]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp [hlt]; omega)]
      simp only [List.length_append, hlt, List.getElem?_drop]
      congr 1; omega

private theorem write64_u32Bytes_pair (n : Nat) (f : Nat → BitVec 32) (idx : Nat)
    (v0 v1 : BitVec 32) (h : idx + 2 ≤ n) :
    ByteSlice.write64 (u32Bytes n f) (4 * idx)
      (((v1.zeroExtend 64) <<< 32) ||| (v0.zeroExtend 64)) =
      u32Bytes n (setPair f idx v0 v1) := by
  apply List.ext_getElem?
  intro k
  have hlen : (ByteSlice.unpackLE 8 (((v1.zeroExtend 64) <<< 32) ||| (v0.zeroExtend 64))).length = 8 := by
    simp [ByteSlice.unpackLE]
  rw [ByteSlice.write64, ByteSlice.writeLE, write_getElem? _ _ _ _ (by simp [hlen]; omega), hlen,
    u32Bytes_getElem?, u32Bytes_getElem?]
  by_cases h1 : k < 4 * idx
  · have hk : k < 4 * n := by omega
    have hd : k / 4 ≠ idx ∧ k / 4 ≠ idx + 1 := by omega
    simp [setPair, h1, hk, hd.1, hd.2]
  · by_cases h2 : k < 4 * idx + 8
    · have hk : k < 4 * n := by omega
      obtain ⟨d, rfl⟩ : ∃ d, k = 4 * idx + d := ⟨k - 4 * idx, by omega⟩
      have hd8 : d < 8 := by omega
      simp only [h1, h2, hk, ↓reduceIte, Nat.add_sub_cancel_left, ByteSlice.unpackLE, setPair]
      obtain ⟨t, r, rfl, ht, hr⟩ : ∃ t r, d = 4 * t + r ∧ t < 2 ∧ r < 4 :=
        ⟨d / 4, d % 4, by omega, by omega, by omega⟩
      have e1 : (4 * idx + (4 * t + r)) / 4 = idx + t := by omega
      have e2 : (4 * idx + (4 * t + r)) % 4 = r := by omega
      rw [e1, e2, List.getElem?_map, List.getElem?_range (by omega)]
      have ht' : t = 0 ∨ t = 1 := by omega
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases ht' with rfl | rfl <;> rcases hr' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide
    · by_cases hk : k < 4 * n
      · have hd : k / 4 ≠ idx ∧ k / 4 ≠ idx + 1 := by omega
        simp [setPair, h1, h2, hk, hd.1, hd.2]
      · simp [h1, h2, hk]

/-- 32-bit `stp wt1, wt2, [rb, #off]` into `F ∗ u32Buf outBase cap arr` at word index `idx`. -/
theorem step_out_stp32 {prog : Program} {tgt : BitVec 64} {s : State} {F : SepProp}
    {post : State → SepProp → Prop} {pc pc' : BitVec 64}
    {rt1 rt2 : Reg} {rb : Reg} {off : BitVec 64} {outBase : BitVec 64} {cap : Nat}
    {arr : Nat → BitVec 32} {v0 v1 : BitVec 32} (idx : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stp .W32 rt1 rt2 (.Offset rb off)))
    (hsp : checkAddrSPAligned s (.Offset rb off) = true)
    (hea : s.readReg64 rb + off = outBase + BitVec.ofNat 64 (4 * idx))
    (hv0 : s.readReg32 rt1 = v0) (hv1 : s.readReg32 rt2 = v1)
    (hidx : idx + 2 ≤ cap)
    (hpc' : pc + 4#64 = pc')
    (hnext : ∀ m' : Memory, SepWP prog tgt ((s.setPC pc').setMem m')
      (F ∗ u32Buf outBase cap (setPair arr idx v0 v1)) post) :
    SepWP prog tgt s (F ∗ u32Buf outBase cap arr) post := by
  subst hpc'
  have haddr : evalAddrMode s (.Offset rb off) = (outBase + BitVec.ofNat 64 (4 * idx), none) := by
    show (s.readReg64 rb + off, none) = _
    rw [hea]
  have hval : (((s.readReg32 rt2).zeroExtend 64) <<< 32) ||| ((s.readReg32 rt1).zeroExtend 64) =
      (((v1.zeroExtend 64) <<< 32) ||| (v0.zeroExtend 64)) := by
    rw [hv0, hv1]
  have hstore : SepStore64 (outBase + BitVec.ofNat 64 (4 * idx))
      (((v1.zeroExtend 64) <<< 32) ||| (v0.zeroExtend 64))
      (F ∗ u32Buf outBase cap arr) (F ∗ u32Buf outBase cap (setPair arr idx v0 v1)) := by
    have h0 := SepStore64.of_pointsToBytes_here
      (outBase + BitVec.ofNat 64 (4 * idx)) outBase (u32Bytes cap arr) (4 * idx)
      (((v1.zeroExtend 64) <<< 32) ||| (v0.zeroExtend 64)) (by simp; omega) rfl
    rw [write64_u32Bytes_pair cap arr idx v0 v1 hidx] at h0
    exact h0.right
  exact SepWP.step_stp32_64 hpc hrun hfetch hsp haddr hval hstore rfl hnext

/-! ## Part 4: Preserved Register Lists -/

/-- GPRs preserved by `utf8_stage1b_dispatch_spec` (`0x78c..0x7bc`). -/
def dispatchKeptGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- GPRs preserved by `utf8_flatten_le8_spec` (`0x7c0..0x878`). -/
def flattenLe8KeptGprs : List Reg :=
  [.x0, .x1, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers preserved by both `0x78c..0x7bc` and `0x7c0..0x878`. -/
def bidirKeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-! ## Part 5: SWAR Popcount + `≤ 8` Dispatch (`0x78c..0x7bc`) -/

private theorem ult_ofNat64 (k n : Nat) (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 n) = decide (k < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]

/-- **Mode 2 Stage 1B SWAR Popcount + `≤ 8` Dispatch** (`0x78c → utf8_flatten_gt8 / 0x7c0`).

    Computes `x11 = swarBytePopcnt mask`, `x17 = x11 * 0x0101010101010101`,
    `x15 = x17 >>> 56 = popcnt(mask)`, and branches to `base + Stage1Labels.utf8_flatten_gt8`
    if `8 < (bitsOfU64 mask).length`, or falls through to `base + 0x830#64` otherwise.
    Memory (`P`) is untouched. -/
theorem utf8_stage1b_dispatch_spec (base mask : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x7fc#64) (hrun : s.status = .Running)
    (hx10 : s.readReg64 .x10 = mask)
    (hx29 : s.readReg64 .x29 = 0x0101010101010101#64) :
    SepWP (stage1WordsProgram base)
      (if 8 < (bitsOfU64 mask).length then base + Stage1Labels.utf8_flatten_gt8
       else base + 0x830#64) s P
      (fun sf Pf =>
        Pf = P ∧
        sf.readReg64 .x10 = mask ∧
        sf.readReg64 .x11 = swarBytePopcnt mask ∧
        sf.readReg64 .x17 = swarBytePopcnt mask * 0x0101010101010101#64 ∧
        sf.readReg64 .x15 = (swarBytePopcnt mask * 0x0101010101010101#64) >>> 56 ∧
        sf.readReg64 .x15 = BitVec.ofNat 64 (bitsOfU64 mask).length ∧
        sf.sp = s.sp ∧
        GprsEq dispatchKeptGprs s sf ∧
        VregsEq bidirKeptVregs s sf) := by
  have hf78c := stage1_fetch base stage1_decode_0x7fc
  have hf790 := stage1_fetch base stage1_decode_0x800
  have hf794 := stage1_fetch base stage1_decode_0x804
  have hf798 := stage1_fetch base stage1_decode_0x808
  have hf79c := stage1_fetch base stage1_decode_0x80c
  have hf7a0 := stage1_fetch base stage1_decode_0x810
  have hf7a4 := stage1_fetch base stage1_decode_0x814
  have hf7a8 := stage1_fetch base stage1_decode_0x818
  have hf7ac := stage1_fetch base stage1_decode_0x81c
  have hf7b0 := stage1_fetch base stage1_decode_0x820
  have hf7b4 := stage1_fetch base stage1_decode_0x824
  have hf7b8 := stage1_fetch base stage1_decode_0x828
  have hf7bc := stage1_fetch base stage1_decode_0x82c
  generalize stage1WordsProgram base = prog at *
  sym_block
  wp_sym_steps 1
  have hswar :
      ((((mask - ((mask >>> 1) &&& 0x5555555555555555#64)) &&& 0x3333333333333333#64) +
        (((mask - ((mask >>> 1) &&& 0x5555555555555555#64)) >>> 2) &&& 0x3333333333333333#64)) +
       ((((mask - ((mask >>> 1) &&& 0x5555555555555555#64)) &&& 0x3333333333333333#64) +
         (((mask - ((mask >>> 1) &&& 0x5555555555555555#64)) >>> 2) &&& 0x3333333333333333#64)) >>> 4)) &&&
      0x0f0f0f0f0f0f0f0f#64 = swarBytePopcnt mask := rfl
  have hpop := swarBytePopcnt_mul_lsr56 mask
  have hlen64 := bitsOfU64_length_le_64 mask
  have hult : (8#64).ult ((swarBytePopcnt mask * 0x0101010101010101#64) >>> 56) =
      decide (8 < (bitsOfU64 mask).length) := by
    rw [hpop]
    exact ult_ofNat64 8 (bitsOfU64 mask).length (by decide) (by omega)
  have hpc_eq :
      (if (8#64).ult ((swarBytePopcnt mask * 0x0101010101010101#64) >>> 56) = true
       then base + 2420#64 else base + 2096#64) =
      (if 8 < (bitsOfU64 mask).length then base + Stage1Labels.utf8_flatten_gt8
       else base + 0x830#64) := by
    rw [hult]
    by_cases hgt : 8 < (bitsOfU64 mask).length <;> simp [hgt, Stage1Labels.utf8_flatten_gt8]
  refine SepWP.done (Eq.trans (by wp_norm_lhs) hpc_eq) (by wp_norm_lhs) ?_
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · wp_norm_lhs
  · wp_norm_lhs
  · wp_norm_lhs
  · rw [hpop]; wp_norm_lhs
  · wp_norm_lhs
  · wp_norm_lhs
  · simp only [GprsEq, dispatchKeptGprs, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals wp_norm_goal
  · simp only [VregsEq, bidirKeptVregs, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals wp_norm_goal

/-! ## Part 6: Bidirectional 8-bit CTZ/CLZ Flattener (`0x7c0..0x878 → utf8_nobs_done`) -/

private theorem add_out_offset (outBase : BitVec 64) (a b : Nat) :
    outBase + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 b <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (a + b)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h4 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h4]
  have hmul : (b % 2 ^ 64 * 4) % 2 ^ 64 = (4 * b) % 2 ^ 64 := by
    rw [Nat.mul_comm (b % 2 ^ 64) 4, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  omega

private theorem add_out_sub8 (outBase : BitVec 64) (k : Nat) (hk : 2 ≤ k) :
    outBase + BitVec.ofNat 64 (4 * k) - 8#64 =
      outBase + BitVec.ofNat 64 (4 * (k - 2)) := by
  rw [show 4 * k = 4 * (k - 2) + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

private theorem add_out_sub16 (outBase : BitVec 64) (k : Nat) (hk : 4 ≤ k) :
    outBase + BitVec.ofNat 64 (4 * k) - 16#64 =
      outBase + BitVec.ofNat 64 (4 * (k - 4)) := by
  rw [show 4 * k = 4 * (k - 4) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
    BitVec.add_sub_cancel]

private theorem add_out_add8 (outBase : BitVec 64) (k : Nat) :
    outBase + BitVec.ofNat 64 (4 * k) + 8#64 =
      outBase + BitVec.ofNat 64 (4 * (k + 2)) := by
  rw [show 4 * (k + 2) = 4 * k + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]

private theorem trunc32_ofNat64 (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]

/-- Pure correctness of the 4 bidirectional `setPair` stores for `popcnt(mask) ≤ 8`. -/
theorem bidir8_arr_spec (mask : BitVec 64) (baseIdx : BitVec 32) (written : Nat)
    (arr : Nat → BitVec 32) (hle : (bitsOfU64 mask).length ≤ 8) :
    let cnt := (bitsOfU64 mask).length
    let effCnt := if 4 < cnt then cnt else 4
    let y0 := reverseBits mask
    let y1 := y0 &&& (y0 - 1#64)
    let y2 := y1 &&& (y1 - 1#64)
    let y3 := y2 &&& (y2 - 1#64)
    let h0 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y0 &&& ~~~(y0 - 1#64)))
    let h1 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y1 &&& ~~~(y1 - 1#64)))
    let h2 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y2 &&& ~~~(y2 - 1#64)))
    let h3 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y3 &&& ~~~(y3 - 1#64)))
    let m0 := mask
    let m1 := m0 &&& (m0 - 1#64)
    let m2 := m1 &&& (m1 - 1#64)
    let m3 := m2 &&& (m2 - 1#64)
    let l0 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m0))
    let l1 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m1))
    let l2 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m2))
    let l3 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m3))
    let arr1 := setPair arr  (written + effCnt - 2) h1 h0
    let arr2 := setPair arr1 (written + effCnt - 4) h3 h2
    let arr3 := setPair arr2 written                l0 l1
    let arr4 := setPair arr3 (written + 2)          l2 l3
    (∀ j, j < written → arr4 j = arr j) ∧
    (∀ k (hk : k < (bitsOfU64 mask).length),
      arr4 (written + k) = baseIdx + BitVec.ofNat 32 ((bitsOfU64 mask)[k])) := by
  intro cnt effCnt y0 y1 y2 y3 h0 h1 h2 h3 m0 m1 m2 m3 l0 l1 l2 l3 arr1 arr2 arr3 arr4
  have heff_ge : 4 ≤ effCnt := by dsimp only [effCnt]; split <;> omega
  constructor
  · intro j hj
    simp only [arr4, arr3, arr2, arr1, setPair]
    have n1 : j ≠ written + 2 := by omega
    have n2 : j ≠ written + 2 + 1 := by omega
    have n3 : j ≠ written := by omega
    have n4 : j ≠ written + 1 := by omega
    have n5 : j ≠ written + effCnt - 4 := by omega
    have n6 : j ≠ written + effCnt - 4 + 1 := by omega
    have n7 : j ≠ written + effCnt - 2 := by omega
    have n8 : j ≠ written + effCnt - 2 + 1 := by omega
    simp [n1, n2, n3, n4, n5, n6, n7, n8]
  · intro k hk
    by_cases hk4 : k < 4
    · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hkcases with rfl | rfl | rfl | rfl
      · simp only [Nat.add_zero, arr4, arr3, setPair]
        have n1 : written ≠ written + 2 := by omega
        have n2 : written ≠ written + 2 + 1 := by omega
        simp only [n1, n2, ↓reduceIte, l0, m0]
        simpa [clearLsbN] using congrArg (fun v => baseIdx + BitVec.ofNat 32 v)
          (clz_rbit_clearLsbN mask 0 hk)
      · simp only [arr4, arr3, setPair]
        have n1 : written + 1 ≠ written + 2 := by omega
        have n2 : written + 1 ≠ written + 2 + 1 := by omega
        have n3 : written + 1 ≠ written := by omega
        simp only [n1, n2, n3, ↓reduceIte, l1, m1, m0]
        simpa [clearLsbN] using congrArg (fun v => baseIdx + BitVec.ofNat 32 v)
          (clz_rbit_clearLsbN mask 1 hk)
      · simp only [arr4, setPair]
        simp only [↓reduceIte, l2, m2, m1, m0]
        simpa [clearLsbN] using congrArg (fun v => baseIdx + BitVec.ofNat 32 v)
          (clz_rbit_clearLsbN mask 2 hk)
      · simp only [arr4, setPair]
        have n1 : written + 3 ≠ written + 2 := by omega
        simp only [n1, ↓reduceIte, l3, m3, m2, m1, m0]
        simpa [clearLsbN] using congrArg (fun v => baseIdx + BitVec.ofNat 32 v)
          (clz_rbit_clearLsbN mask 3 hk)
    · have hgt4 : 4 < cnt := by omega
      have heff : effCnt = cnt := by simp [effCnt, hgt4]
      have n1 : written + k ≠ written + 2 := by omega
      have n2 : written + k ≠ written + 2 + 1 := by omega
      have n3 : written + k ≠ written := by omega
      have n4 : written + k ≠ written + 1 := by omega
      simp only [arr4, arr3, arr2, arr1, setPair, n1, n2, n3, n4, ↓reduceIte, heff]
      have hd : cnt - 1 - k = 0 ∨ cnt - 1 - k = 1 ∨ cnt - 1 - k = 2 ∨ cnt - 1 - k = 3 := by omega
      rcases hd with h0' | h1' | h2' | h3'
      · have m1 : written + k ≠ written + cnt - 4 := by omega
        have m2 : written + k ≠ written + cnt - 4 + 1 := by omega
        have m3 : written + k ≠ written + cnt - 2 := by omega
        have e0 : written + k = written + cnt - 2 + 1 := by omega
        rw [if_neg m1, if_neg m2, if_neg m3, if_pos e0]
        simp only [h0, y0]
        have hc := clz_isolate_clearLsbN_rbit mask 0 (by omega)
        have hk_eq : (bitsOfU64 mask).length - 1 - 0 = k := by omega
        simp only [clearLsbN, hk_eq] at hc
        rw [hc]
      · have m1 : written + k ≠ written + cnt - 4 := by omega
        have m2 : written + k ≠ written + cnt - 4 + 1 := by omega
        have e1 : written + k = written + cnt - 2 := by omega
        rw [if_neg m1, if_neg m2, if_pos e1]
        simp only [h1, y1, y0]
        have hc := clz_isolate_clearLsbN_rbit mask 1 (by omega)
        have hk_eq : (bitsOfU64 mask).length - 1 - 1 = k := by omega
        simp only [clearLsbN, hk_eq] at hc
        rw [hc]
      · have m1 : written + k ≠ written + cnt - 4 := by omega
        have e2 : written + k = written + cnt - 4 + 1 := by omega
        rw [if_neg m1, if_pos e2]
        simp only [h2, y2, y1, y0]
        have hc := clz_isolate_clearLsbN_rbit mask 2 (by omega)
        have hk_eq : (bitsOfU64 mask).length - 1 - 2 = k := by omega
        simp only [clearLsbN, hk_eq] at hc
        rw [hc]
      · have e3 : written + k = written + cnt - 4 := by omega
        rw [if_pos e3]
        simp only [h3, y3, y2, y1, y0]
        have hc := clz_isolate_clearLsbN_rbit mask 3 (by omega)
        have hk_eq : (bitsOfU64 mask).length - 1 - 3 = k := by omega
        simp only [clearLsbN, hk_eq] at hc
        rw [hc]

/-- **Mode 2 Bidirectional 8-bit CTZ/CLZ Flattener** (`0x7c0 → utf8_nobs_done`).

    Given `x10 = mask`, `x15 = popcnt(mask) ≤ 8`, `w26 = baseIdx`, `x2 = out + 4 * written`,
    and `written + 8 ≤ cap`, writes all `popcnt(mask)` indices `baseIdx + bit_k` into
    `arr[written .. written + cnt)` without modifying `arr[0 .. written)`, advances
    `x2 := out + 4 * (written + cnt)`, and preserves `x0, x1, x16, x18..x30, sp, v8..v13, v24..v31`. -/
theorem utf8_flatten_le8_spec (base outBase mask : BitVec 64) (baseIdx : BitVec 32)
    (written cap : Nat) (arr : Nat → BitVec 32) (s : State) (F : SepProp)
    (hpc : s.pc = base + 0x830#64) (hrun : s.status = .Running)
    (hx10 : s.readReg64 .x10 = mask)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 (bitsOfU64 mask).length)
    (hle : (bitsOfU64 mask).length ≤ 8)
    (hx26 : (s.readReg64 .x26).truncate 32 = baseIdx)
    (hx2 : s.readReg64 .x2 = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + 8 ≤ cap) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_done) s
      (F ∗ u32Buf outBase cap arr)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        Pf = (F ∗ u32Buf outBase cap arr') ∧
        (∀ j, j < written → arr' j = arr j) ∧
        (∀ k (hk : k < (bitsOfU64 mask).length),
          arr' (written + k) = baseIdx + BitVec.ofNat 32 ((bitsOfU64 mask)[k])) ∧
        sf.readReg64 .x2 = outBase + BitVec.ofNat 64 (4 * (written + (bitsOfU64 mask).length)) ∧
        sf.sp = s.sp ∧
        GprsEq flattenLe8KeptGprs s sf ∧
        VregsEq bidirKeptVregs s sf) := by
  have hf7c0 := stage1_fetch base stage1_decode_0x830
  have hf7c4 := stage1_fetch base stage1_decode_0x834
  have hf7c8 := stage1_fetch base stage1_decode_0x838
  have hf7cc := stage1_fetch base stage1_decode_0x83c
  have hf7d0 := stage1_fetch base stage1_decode_0x840
  have hf7d4 := stage1_fetch base stage1_decode_0x844
  have hf7d8 := stage1_fetch base stage1_decode_0x848
  have hf7dc := stage1_fetch base stage1_decode_0x84c
  have hf7e0 := stage1_fetch base stage1_decode_0x850
  have hf7e4 := stage1_fetch base stage1_decode_0x854
  have hf7e8 := stage1_fetch base stage1_decode_0x858
  have hf7ec := stage1_fetch base stage1_decode_0x85c
  have hf7f0 := stage1_fetch base stage1_decode_0x860
  have hf7f4 := stage1_fetch base stage1_decode_0x864
  have hf7f8 := stage1_fetch base stage1_decode_0x868
  have hf7fc := stage1_fetch base stage1_decode_0x86c
  have hf800 := stage1_fetch base stage1_decode_0x870
  have hf804 := stage1_fetch base stage1_decode_0x874
  have hf808 := stage1_fetch base stage1_decode_0x878
  have hf80c := stage1_fetch base stage1_decode_0x87c
  have hf810 := stage1_fetch base stage1_decode_0x880
  have hf814 := stage1_fetch base stage1_decode_0x884
  have hf818 := stage1_fetch base stage1_decode_0x888
  have hf81c := stage1_fetch base stage1_decode_0x88c
  have hf820 := stage1_fetch base stage1_decode_0x890
  have hf824 := stage1_fetch base stage1_decode_0x894
  have hf828 := stage1_fetch base stage1_decode_0x898
  have hf82c := stage1_fetch base stage1_decode_0x89c
  have hf830 := stage1_fetch base stage1_decode_0x8a0
  have hf834 := stage1_fetch base stage1_decode_0x8a4
  have hf838 := stage1_fetch base stage1_decode_0x8a8
  have hf83c := stage1_fetch base stage1_decode_0x8ac
  have hf840 := stage1_fetch base stage1_decode_0x8b0
  have hf844 := stage1_fetch base stage1_decode_0x8b4
  have hf848 := stage1_fetch base stage1_decode_0x8b8
  have hf84c := stage1_fetch base stage1_decode_0x8bc
  have hf850 := stage1_fetch base stage1_decode_0x8c0
  have hf854 := stage1_fetch base stage1_decode_0x8c4
  have hf858 := stage1_fetch base stage1_decode_0x8c8
  have hf85c := stage1_fetch base stage1_decode_0x8cc
  have hf860 := stage1_fetch base stage1_decode_0x8d0
  have hf864 := stage1_fetch base stage1_decode_0x8d4
  have hf868 := stage1_fetch base stage1_decode_0x8d8
  have hf86c := stage1_fetch base stage1_decode_0x8dc
  have hf870 := stage1_fetch base stage1_decode_0x8e0
  have hf874 := stage1_fetch base stage1_decode_0x8e4
  have hf878 := stage1_fetch base stage1_decode_0x8e8
  generalize stage1WordsProgram base = prog at *
  have hcv : ∀ X : BitVec 64, BitVec.ofNat 32 (countLeadingZeros X) = X.clz.truncate 32 := by
    intro X; rw [← ProofLib.ofNat_countLeadingZeros64, trunc32_ofNat64]
  let cnt : Nat := (bitsOfU64 mask).length
  let effCnt : Nat := if 4 < cnt then cnt else 4
  have heff_ge : 4 ≤ effCnt := by dsimp only [effCnt]; split <;> omega
  have heff_le : effCnt ≤ 8 := by dsimp only [effCnt]; split <;> omega
  have hcsel : (if (4#64).ult (BitVec.ofNat 64 cnt) = true
      then BitVec.ofNat 64 cnt else 4#64) = BitVec.ofNat 64 effCnt := by
    have hult := ult_ofNat64 4 cnt (by decide) (by omega)
    rw [hult]
    dsimp only [effCnt]
    by_cases h4 : 4 < cnt <;> simp [h4]
  let y0 := reverseBits mask
  let y1 := y0 &&& (y0 - 1#64)
  let y2 := y1 &&& (y1 - 1#64)
  let y3 := y2 &&& (y2 - 1#64)
  let h0 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y0 &&& ~~~(y0 - 1#64)))
  let h1 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y1 &&& ~~~(y1 - 1#64)))
  let h2 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y2 &&& ~~~(y2 - 1#64)))
  let h3 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (y3 &&& ~~~(y3 - 1#64)))
  let m0 := mask
  let m1 := m0 &&& (m0 - 1#64)
  let m2 := m1 &&& (m1 - 1#64)
  let m3 := m2 &&& (m2 - 1#64)
  let l0 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m0))
  let l1 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m1))
  let l2 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m2))
  let l3 := baseIdx + BitVec.ofNat 32 (countLeadingZeros (reverseBits m3))
  -- Block 1: 0x7c0..0x7f8 (compute x4 and high bits 0, 1)
  sym_block
  -- Store 1 (0x7fc): stp w9, w8, [x4, #-8]
  refine step_out_stp32 (pc' := base + 0x870#64) (v0 := h1) (v1 := h0) (written + effCnt - 2)
    (by wp_norm_lhs) (by wp_norm_lhs) hf7fc rfl
    (by refine Eq.trans (by wp_norm_lhs) ?_
        rw [hcsel, add_out_offset, add_out_sub8 _ _ (by omega)])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by omega) (by rw [BitVec.add_assoc]; rfl) ?_
  intro mem1
  -- Block 2: 0x800..0x820 (high bits 2, 3)
  sym_block
  -- Store 2 (0x824): stp w9, w8, [x4, #-16]
  refine step_out_stp32 (pc' := base + 0x898#64) (v0 := h3) (v1 := h2) (written + effCnt - 4)
    (by wp_norm_lhs) (by wp_norm_lhs) hf824 rfl
    (by refine Eq.trans (by wp_norm_lhs) ?_
        rw [hcsel, add_out_offset, add_out_sub16 _ _ (by omega)])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by omega) (by rw [BitVec.add_assoc]; rfl) ?_
  intro mem2
  -- Block 3: 0x828..0x84c (low bits 0, 1)
  sym_block
  -- Store 3 (0x850): stp w8, w9, [x2]
  refine step_out_stp32 (pc' := base + 0x8c4#64) (v0 := l0) (v1 := l1) written
    (by wp_norm_lhs) (by wp_norm_lhs) hf850 rfl
    (by refine Eq.trans (by wp_norm_lhs) ?_
        rfl)
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by omega) (by rw [BitVec.add_assoc]; rfl) ?_
  intro mem3
  -- Block 4: 0x854..0x870 (low bits 2, 3)
  sym_block
  -- Store 4 (0x874): stp w8, w9, [x2, #8]
  refine step_out_stp32 (pc' := base + 0x8e8#64) (v0 := l2) (v1 := l3) (written + 2)
    (by wp_norm_lhs) (by wp_norm_lhs) hf874 rfl
    (by refine Eq.trans (by wp_norm_lhs) ?_
        exact add_out_add8 outBase written)
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by refine Eq.trans (by wp_norm_lhs) ?_
        simp only [h0, h1, h2, h3, l0, l1, l2, l3, y0, y1, y2, y3, m0, m1, m2, m3, hcv,
          ProofLib.reverseBits_eq_reverse])
    (by omega) (by rw [BitVec.add_assoc]; rfl) ?_
  intro mem4
  -- Block 5: 0x878 (add x2, x2, x15, lsl #2 → 0x87c)
  sym_block
  have hspec := bidir8_arr_spec mask baseIdx written arr hle
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, hspec.1, hspec.2, ?_, ?_, ?_, ?_⟩
  · exact Eq.trans (by wp_norm_lhs) (add_out_offset outBase written cnt)
  · wp_norm_lhs
  · simp only [GprsEq, flattenLe8KeptGprs, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals wp_norm_goal
  · simp only [VregsEq, bidirKeptVregs, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    repeat' apply And.intro
    all_goals wp_norm_goal

end SimdJson.Proofs.Bidir8Asm
