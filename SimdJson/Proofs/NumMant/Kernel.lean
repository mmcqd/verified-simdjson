import SimdJson.Proofs.NumMant.NatLanes

/-!
# Number mantissa: the digit reduction after the `tbl`

`mul.16b` by `v21`, `uaddlp`, `mul.8h` by `v22`, `uaddlp`, `mul.4s` by `v23`, `addp.4s`: if
the 16 byte lanes `t 0 … t 15` are at most 9, word 0 of the result is the decimal value of
`t 0 … t 7` and word 1 that of `t 8 … t 15`.
-/

namespace SimdJson.Stage2.NumMant

/-- `v21`: bytes `10, 1, 10, 1, …`. -/
abbrev C21 : BitVec 128 := 0x010a010a010a010a010a010a010a010a#128
/-- `v22`: halfwords `100, 1, 100, 1, …`. -/
abbrev C22 : BitVec 128 := 0x00010064000100640001006400010064#128
/-- `v23`: words `10000, 1, 10000, 1`. -/
abbrev C23 : BitVec 128 := 0x00000001000027100000000100002710#128

/-- The reduction (`v4` after `addp.4s`) of the `tbl` result `T`. -/
def kRed (T : BitVec 128) : BitVec 128 :=
  addp4 (mulV 32 (uaddlp 16 (mulV 16 (uaddlp 8 (mulV 8 T C21)) C22)) C23)
    (mulV 32 (uaddlp 16 (mulV 16 (uaddlp 8 (mulV 8 T C21)) C22)) C23)

/-- Decimal value of the 8 numbers `t a, …, t (a + 7)`. -/
def dec8 (t : Nat → Nat) (a : Nat) : Nat :=
  t a * 10000000 + t (a + 1) * 1000000 + t (a + 2) * 100000 + t (a + 3) * 10000 +
    t (a + 4) * 1000 + t (a + 5) * 100 + t (a + 6) * 10 + t (a + 7)

theorem kRed_lanes (T : BitVec 128) (h : ∀ i, i < 16 → n8 T i ≤ 9) :
    n32 (kRed T) 0 = dec8 (n8 T) 0 ∧ n32 (kRed T) 1 = dec8 (n8 T) 8 := by
  unfold kRed dec8
  generalize hM1 : mulV 8 T C21 = M1
  generalize hU1 : uaddlp 8 M1 = U1
  generalize hM2 : mulV 16 U1 C22 = M2
  generalize hU2 : uaddlp 16 M2 = U2
  generalize hM3 : mulV 32 U2 C23 = M3
  have t0 := h 0 (by decide)
  have m1_0 : n8 M1 0 = n8 T 0 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 0 = 10 by decide]; omega
  have t1 := h 1 (by decide)
  have m1_1 : n8 M1 1 = n8 T 1 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 1 = 1 by decide]; omega
  have t2 := h 2 (by decide)
  have m1_2 : n8 M1 2 = n8 T 2 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 2 = 10 by decide]; omega
  have t3 := h 3 (by decide)
  have m1_3 : n8 M1 3 = n8 T 3 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 3 = 1 by decide]; omega
  have t4 := h 4 (by decide)
  have m1_4 : n8 M1 4 = n8 T 4 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 4 = 10 by decide]; omega
  have t5 := h 5 (by decide)
  have m1_5 : n8 M1 5 = n8 T 5 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 5 = 1 by decide]; omega
  have t6 := h 6 (by decide)
  have m1_6 : n8 M1 6 = n8 T 6 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 6 = 10 by decide]; omega
  have t7 := h 7 (by decide)
  have m1_7 : n8 M1 7 = n8 T 7 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 7 = 1 by decide]; omega
  have t8 := h 8 (by decide)
  have m1_8 : n8 M1 8 = n8 T 8 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 8 = 10 by decide]; omega
  have t9 := h 9 (by decide)
  have m1_9 : n8 M1 9 = n8 T 9 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 9 = 1 by decide]; omega
  have t10 := h 10 (by decide)
  have m1_10 : n8 M1 10 = n8 T 10 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 10 = 10 by decide]; omega
  have t11 := h 11 (by decide)
  have m1_11 : n8 M1 11 = n8 T 11 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 11 = 1 by decide]; omega
  have t12 := h 12 (by decide)
  have m1_12 : n8 M1 12 = n8 T 12 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 12 = 10 by decide]; omega
  have t13 := h 13 (by decide)
  have m1_13 : n8 M1 13 = n8 T 13 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 13 = 1 by decide]; omega
  have t14 := h 14 (by decide)
  have m1_14 : n8 M1 14 = n8 T 14 * 10 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 14 = 10 by decide]; omega
  have t15 := h 15 (by decide)
  have m1_15 : n8 M1 15 = n8 T 15 * 1 := by
    rw [← hM1, n8_mul16 _ _ _ (by decide), show n8 C21 15 = 1 by decide]; omega
  have u1_0 : n16 U1 0 = n8 M1 0 + n8 M1 1 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_0 : n16 M2 0 = n16 U1 0 * 100 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 0 = 100 by decide]; omega
  have u1_1 : n16 U1 1 = n8 M1 2 + n8 M1 3 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_1 : n16 M2 1 = n16 U1 1 * 1 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 1 = 1 by decide]; omega
  have u1_2 : n16 U1 2 = n8 M1 4 + n8 M1 5 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_2 : n16 M2 2 = n16 U1 2 * 100 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 2 = 100 by decide]; omega
  have u1_3 : n16 U1 3 = n8 M1 6 + n8 M1 7 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_3 : n16 M2 3 = n16 U1 3 * 1 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 3 = 1 by decide]; omega
  have u1_4 : n16 U1 4 = n8 M1 8 + n8 M1 9 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_4 : n16 M2 4 = n16 U1 4 * 100 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 4 = 100 by decide]; omega
  have u1_5 : n16 U1 5 = n8 M1 10 + n8 M1 11 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_5 : n16 M2 5 = n16 U1 5 * 1 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 5 = 1 by decide]; omega
  have u1_6 : n16 U1 6 = n8 M1 12 + n8 M1 13 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_6 : n16 M2 6 = n16 U1 6 * 100 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 6 = 100 by decide]; omega
  have u1_7 : n16 U1 7 = n8 M1 14 + n8 M1 15 := by
    rw [← hU1, n16_uaddlp8 _ _ (by decide)]
  have m2_7 : n16 M2 7 = n16 U1 7 * 1 := by
    rw [← hM2, n16_mul8h _ _ _ (by decide), show n16 C22 7 = 1 by decide]; omega
  have u2_0 : n32 U2 0 = n16 M2 0 + n16 M2 1 := by
    rw [← hU2, n32_uaddlp16 _ _ (by decide)]
  have m3_0 : n32 M3 0 = n32 U2 0 * 10000 := by
    rw [← hM3, n32_mul4s _ _ _ (by decide), show n32 C23 0 = 10000 by decide]; omega
  have u2_1 : n32 U2 1 = n16 M2 2 + n16 M2 3 := by
    rw [← hU2, n32_uaddlp16 _ _ (by decide)]
  have m3_1 : n32 M3 1 = n32 U2 1 * 1 := by
    rw [← hM3, n32_mul4s _ _ _ (by decide), show n32 C23 1 = 1 by decide]; omega
  have u2_2 : n32 U2 2 = n16 M2 4 + n16 M2 5 := by
    rw [← hU2, n32_uaddlp16 _ _ (by decide)]
  have m3_2 : n32 M3 2 = n32 U2 2 * 10000 := by
    rw [← hM3, n32_mul4s _ _ _ (by decide), show n32 C23 2 = 10000 by decide]; omega
  have u2_3 : n32 U2 3 = n16 M2 6 + n16 M2 7 := by
    rw [← hU2, n32_uaddlp16 _ _ (by decide)]
  have m3_3 : n32 M3 3 = n32 U2 3 * 1 := by
    rw [← hM3, n32_mul4s _ _ _ (by decide), show n32 C23 3 = 1 by decide]; omega
  rw [n32_addp4_0, n32_addp4_1]
  simp only [Nat.zero_add, Nat.reduceAdd]
  constructor <;> omega

end SimdJson.Stage2.NumMant
