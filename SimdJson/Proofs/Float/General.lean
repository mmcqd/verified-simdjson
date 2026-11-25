import SimdJson.Proofs.Float.Kernel

/-!
# `elGeneral` returns the correctly rounded double whenever it does not fall back
-/

namespace SimdJson.Proofs.Float

open SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2

theorem nearestBits_eq (sig : Nat) (q : Int) (h : 0 < sig) :
    nearestBits sig q = binary64Bits (sig * 10 ^ q.toNat) (10 ^ (-q).toNat) := by
  unfold nearestBits decimalToBinary64
  have h0 : (sig == 0) = false := by simp; omega
  simp only [h0, Bool.false_eq_true, if_false, Option.map_map]
  cases hb : binary64Bits (sig * 10 ^ q.toNat) (10 ^ (-q).toNat) with
  | none => rfl
  | some v =>
    have := binary64Bits_lt hb
    simp only [Option.map_some, Function.comp, Nat.zero_add, UInt64.toNat_ofNat]
    congr 1
    exact Nat.mod_eq_of_lt (by omega)

/-- The exponent bookkeeping: `w · 10^q / 2^u = i · tblN q / (tblD q · 2^(137 + upper))`
    with `u = ⌊217706 q / 2^16⌋ + 10 - lz + upper`. -/
theorem bridge (w : Nat) (q : Int) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) (upper : Nat) :
    sA (w * 10 ^ q.toNat) (fl q + 10 - (clz64 w : Int) + upper) *
        (tblD q * 2 ^ 64 * 2 ^ (73 + upper)) =
      sB (10 ^ (-q).toNat) (fl q + 10 - (clz64 w : Int) + upper) *
        (w * 2 ^ clz64 w * tblN q) := by
  unfold sA sB
  generalize hu : fl q + 10 - (clz64 w : Int) + upper = u
  rcases Int.lt_or_le q 0 with hq | hq
  · have hbl := bitLength_neg hq1 hq
    unfold tblN tblD
    rw [if_neg (by omega), if_neg (by omega), show q.toNat = 0 by omega, Nat.pow_zero,
      Nat.mul_one]
    generalize bitLength (5 ^ (-q).toNat) = bl at *
    generalize hn : (-q).toNat = n at *
    have hE : (-u).toNat + (64 + (73 + upper)) = n + u.toNat + clz64 w + (bl + 127) := by
      omega
    calc w * 2 ^ (-u).toNat * (5 ^ n * 2 ^ 64 * 2 ^ (73 + upper))
        = (w * 5 ^ n) * 2 ^ ((-u).toNat + (64 + (73 + upper))) := by
          rw [Nat.pow_add 2 (-u).toNat, Nat.pow_add 2 64]
          generalize 2 ^ (-u).toNat = x; generalize (2 : Nat) ^ 64 = y
          generalize 2 ^ (73 + upper) = z; generalize 5 ^ n = f
          ac_rfl
      _ = (w * 5 ^ n) * 2 ^ (n + u.toNat + clz64 w + (bl + 127)) := by rw [hE]
      _ = 10 ^ n * 2 ^ u.toNat * (w * 2 ^ clz64 w * 2 ^ (bl + 127)) := by
          rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow, Nat.pow_add 2 (n + u.toNat + clz64 w),
            Nat.pow_add 2 (n + u.toNat), Nat.pow_add 2 n]
          generalize 2 ^ n = x; generalize 2 ^ u.toNat = y; generalize 2 ^ clz64 w = z
          generalize 2 ^ (bl + 127) = t; generalize 5 ^ n = f
          ac_rfl
  · have hbl := bitLength_nonneg hq hq2
    unfold tblN tblD
    rw [if_pos hq, if_pos hq, show (-q).toNat = 0 by omega, Nat.pow_zero, Nat.one_mul]
    generalize bitLength (5 ^ q.toNat) = bl at *
    generalize hn : q.toNat = n at *
    have hE : n + (-u).toNat + ((bl - 128) + 64 + (73 + upper)) =
        u.toNat + clz64 w + (128 - bl) := by
      omega
    calc w * 10 ^ n * 2 ^ (-u).toNat * (2 ^ (bl - 128) * 2 ^ 64 * 2 ^ (73 + upper))
        = (w * 5 ^ n) * 2 ^ (n + (-u).toNat + ((bl - 128) + 64 + (73 + upper))) := by
          rw [show (10 : Nat) = 5 * 2 from rfl, Nat.mul_pow, Nat.pow_add 2 (n + (-u).toNat),
            Nat.pow_add 2 n, Nat.pow_add 2 (bl - 128 + 64), Nat.pow_add 2 (bl - 128)]
          generalize 2 ^ n = x; generalize 2 ^ (-u).toNat = y; generalize 2 ^ (bl - 128) = z
          generalize (2 : Nat) ^ 64 = t; generalize 2 ^ (73 + upper) = r; generalize 5 ^ n = f
          ac_rfl
      _ = (w * 5 ^ n) * 2 ^ (u.toNat + clz64 w + (128 - bl)) := by rw [hE]
      _ = 2 ^ u.toNat * (w * 2 ^ clz64 w * (5 ^ n * 2 ^ (128 - bl))) := by
          rw [Nat.pow_add 2 (u.toNat + clz64 w), Nat.pow_add 2 u.toNat]
          generalize 2 ^ u.toNat = x; generalize 2 ^ clz64 w = y; generalize 2 ^ (128 - bl) = z
          generalize 5 ^ n = f
          ac_rfl

/-- For `q > 23` the value `w · 10^q` is never exactly a 54-bit integer times a power of two:
    `5^q` would divide that integer, but `5^24 > 2^54`. -/
theorem no_exact_big {q : Int} (hq1 : 23 < q) (hq2 : q ≤ 308) (i M c : Nat) (hM0 : 0 < M)
    (hM : M < 2 ^ 54) : i * tblN q ≠ M * (tblD q * 2 ^ 64 * 2 ^ c) := by
  intro h
  unfold tblN tblD at h
  rw [if_pos (by omega), if_pos (by omega)] at h
  have hd : 5 ^ q.toNat ∣ M * 2 ^ (bitLength (5 ^ q.toNat) - 128 + 64 + c) := by
    refine ⟨i * 2 ^ (128 - bitLength (5 ^ q.toNat)), ?_⟩
    rw [Nat.pow_add, Nat.pow_add, ← h]
    ac_rfl
  have hcop : Nat.Coprime (5 ^ q.toNat) (2 ^ (bitLength (5 ^ q.toNat) - 128 + 64 + c)) :=
    Nat.Coprime.pow _ _ (by unfold Nat.Coprime; decide)
  have h1 := Nat.le_of_dvd hM0 (hcop.dvd_of_dvd_mul_right hd)
  have h2 : 5 ^ 24 ≤ 5 ^ q.toNat := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : (2 : Nat) ^ 54 < 5 ^ 24 := by decide
  omega

/-! ## `elGeneral` as `elTail2` of its product -/

/-- The normalized significand. -/
def pI (sig : Nat) : Nat := sig * 2 ^ clz64 sig
/-- The first product `i · thi`. -/
def pP1 (sig : Nat) (q : Int) : Nat := pI sig * (powerOfFive128 q / 2 ^ 64)
/-- The high word of the second product `i · tlo`. -/
def pSec (sig : Nat) (q : Int) : Nat := pI sig * (powerOfFive128 q % 2 ^ 64) / 2 ^ 64
/-- The (possibly refined) high word. -/
def pHi (sig : Nat) (q : Int) : Nat :=
  if pP1 sig q / 2 ^ 64 % 512 = 511 then pP1 sig q / 2 ^ 64 + (pP1 sig q % 2 ^ 64 + pSec sig q) / 2 ^ 64
  else pP1 sig q / 2 ^ 64
/-- The (possibly refined) low word. -/
def pLo (sig : Nat) (q : Int) : Nat :=
  if pP1 sig q / 2 ^ 64 % 512 = 511 then (pP1 sig q % 2 ^ 64 + pSec sig q) % 2 ^ 64
  else pP1 sig q % 2 ^ 64

theorem elGeneral_eq (sig : Nat) (q : Int) (h1 : ¬ q < -342) (h2 : ¬ 308 < q) :
    elGeneral sig q =
      elTail2 q (pHi sig q) (pLo sig q) (pHi sig q / 2 ^ 63)
        (pHi sig q / 2 ^ (pHi sig q / 2 ^ 63 + 9))
        (Int.fdiv (q * 217706) 65536 + 1087 - (clz64 sig : Int) -
          (1 - ((pHi sig q / 2 ^ 63 : Nat) : Int)))
        (pP1 sig q / 2 ^ 64 % 512 = 511) := by
  unfold elGeneral
  rw [if_neg h1, if_neg h2]
  rfl

theorem pHiLo (sig : Nat) (q : Int) :
    pHi sig q * 2 ^ 64 + pLo sig q =
      if pP1 sig q / 2 ^ 64 % 512 = 511 then pP1 sig q + pSec sig q else pP1 sig q := by
  unfold pHi pLo
  split <;> omega

theorem hi_range (hi lo : Nat) (h1 : 2 ^ 63 * 2 ^ 63 ≤ hi * 2 ^ 64 + lo)
    (h2 : hi * 2 ^ 64 + lo < 2 ^ 128) (hlo : lo < 2 ^ 64) : 2 ^ 62 ≤ hi ∧ hi < 2 ^ 64 := by
  omega

theorem elGeneral_rel (sig : Nat) (q : Int) (hs0 : 0 < sig) (hs1 : sig < 2 ^ 64) :
    ElRel (elGeneral sig q) (binary64Bits (sig * 10 ^ q.toNat) (10 ^ (-q).toNat)) := by
  by_cases hq1 : q < -342
  · have ha : 0 < sig * 10 ^ q.toNat := Nat.mul_pos hs0 (Nat.pow_pos (by decide))
    have hb : 0 < 10 ^ (-q).toNat := Nat.pow_pos (by decide)
    have : elGeneral sig q = .zero := by unfold elGeneral; rw [if_pos hq1]
    rw [this]
    show _ = some 0
    apply binary64Bits_tiny ha hb
    rw [show q.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    calc 2 * (sig * 2 ^ 1074) < 2 * (2 ^ 64 * 2 ^ 1074) := by
          have := Nat.mul_lt_mul_of_pos_right hs1 (Nat.two_pow_pos 1074); omega
      _ ≤ 10 ^ 343 := by decide +kernel
      _ ≤ 10 ^ (-q).toNat := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hq2 : 308 < q
  · have ha : 0 < sig * 10 ^ q.toNat := Nat.mul_pos hs0 (Nat.pow_pos (by decide))
    have hb : 0 < 10 ^ (-q).toNat := Nat.pow_pos (by decide)
    have : elGeneral sig q = .infinite := by unfold elGeneral; rw [if_neg hq1, if_pos hq2]
    rw [this]
    show _ = none
    apply binary64Bits_huge ha hb
    rw [show (-q).toNat = 0 by omega, Nat.pow_zero, Nat.one_mul]
    calc 2 ^ 1024 ≤ 10 ^ 309 := by decide +kernel
      _ ≤ 10 ^ q.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ sig * 10 ^ q.toNat := Nat.le_mul_of_pos_left _ hs0
  rw [elGeneral_eq sig q hq1 hq2]
  obtain ⟨hi63, hi64, hlz⟩ := norm_bounds hs0 hs1
  rw [show sig * 2 ^ clz64 sig = pI sig from rfl] at hi63 hi64
  obtain ⟨hT1, hT2⟩ := table_range (q := q) (by omega) (by omega)
  have hD := tblD_pos q
  -- the product and its bounds
  have hPeq := pHiLo sig q
  have hthi : 2 ^ 63 ≤ powerOfFive128 q / 2 ^ 64 := by omega
  have hP1lo : 2 ^ 63 * 2 ^ 63 ≤ pP1 sig q := Nat.mul_le_mul hi63 hthi
  have hiT : pI sig * powerOfFive128 q < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' hi64 hT2
  have hpos : 0 ≤ q → powerOfFive128 q * tblD q ≤ tblN q ∧
      tblN q < (powerOfFive128 q + 1) * tblD q := fun h => tbl_nonneg h
  have hneg : q < 0 → (powerOfFive128 q - 1) * tblD q ≤ tblN q ∧
      tblN q < powerOfFive128 q * tblD q := fun h => tbl_neg h
  have hwin : ∀ X, (pHi sig q * 2 ^ 64 + pLo sig q) * 2 ^ 64 ≤ pI sig * powerOfFive128 q →
      pI sig * powerOfFive128 q + pI sig ≤ X * 2 ^ 64 →
      (pHi sig q * 2 ^ 64 + pLo sig q) * (tblD q * 2 ^ 64) <
          pI sig * tblN q + tblD q * 2 ^ 64 ∧
        (0 ≤ q → (pHi sig q * 2 ^ 64 + pLo sig q) * (tblD q * 2 ^ 64) ≤ pI sig * tblN q) ∧
        pI sig * tblN q < X * (tblD q * 2 ^ 64) := fun X hP hX =>
    prod_window q (by omega) hi64 hD (by omega) hpos hneg hP hX
  -- the two cases of the refinement
  have hcases : (pHi sig q * 2 ^ 64 + pLo sig q) * 2 ^ 64 ≤ pI sig * powerOfFive128 q ∧
      pI sig * powerOfFive128 q + pI sig ≤ (pHi sig q * 2 ^ 64 + pLo sig q + 2 ^ 64) * 2 ^ 64 ∧
      (pP1 sig q / 2 ^ 64 % 512 = 511 →
        pI sig * powerOfFive128 q + pI sig ≤ (pHi sig q * 2 ^ 64 + pLo sig q + 2) * 2 ^ 64) := by
    have hu := prod_unrefined (pI sig) (powerOfFive128 q) hi64
    have hr := prod_refined (pI sig) (powerOfFive128 q) hi64
    rw [show pI sig * (powerOfFive128 q / 2 ^ 64) = pP1 sig q from rfl] at hu hr
    rw [show pI sig * (powerOfFive128 q % 2 ^ 64) / 2 ^ 64 = pSec sig q from rfl] at hr
    split at hPeq
    · rw [hPeq]
      refine ⟨hr.1, Nat.le_trans hr.2 (Nat.mul_le_mul_right _ (by omega)), fun _ => hr.2⟩
    · rw [hPeq]
      exact ⟨hu.1, hu.2, fun h => absurd h ‹_›⟩
  obtain ⟨hc1, hc2, hc3⟩ := hcases
  obtain ⟨w1, w2, w3⟩ := hwin _ hc1 hc2
  have hP128 : pHi sig q * 2 ^ 64 + pLo sig q < 2 ^ 128 := by
    omega
  have hP126 : 2 ^ 63 * 2 ^ 63 ≤ pHi sig q * 2 ^ 64 + pLo sig q := by
    rw [hPeq]; split
    · exact Nat.le_trans hP1lo (Nat.le_add_right _ _)
    · exact hP1lo
  have hlo : pLo sig q < 2 ^ 64 := by unfold pLo; split <;> exact Nat.mod_lt _ (by decide)
  have ha : 0 < sig * 10 ^ q.toNat := Nat.mul_pos hs0 (Nat.pow_pos (by decide))
  have hb : 0 < 10 ^ (-q).toNat := Nat.pow_pos (by decide)
  have hhi : 2 ^ 62 ≤ pHi sig q ∧ pHi sig q < 2 ^ 64 := hi_range _ _ hP126 hP128 hlo
  apply elTail2_rel ha hb q (pHi sig q) (pLo sig q) _ _ _ _ (pI sig * tblN q)
    (tblD q * 2 ^ 64) (Nat.mul_pos hD (Nat.two_pow_pos _)) rfl rfl hlo hhi.1 hhi.2
  · exact w1
  · exact w3
  · intro hr
    exact (hwin _ hc1 (hc3 hr)).2.2
  · intro hr
    unfold pHi; rw [if_neg hr]; exact hr
  · exact w2
  · intro h0 h23
    obtain ⟨hD1, hN⟩ := tbl_small h0 h23
    have hlo0 := (table_small h0 h23).1
    have hsec : pSec sig q = 0 := by unfold pSec; rw [hlo0, Nat.mul_zero, Nat.zero_div]
    have := prod_split (pI sig) (powerOfFive128 q)
    rw [hlo0, Nat.mul_zero, Nat.add_zero] at this
    rw [hD1, hN, Nat.one_mul, hPeq, hsec, Nat.add_zero, ite_self, this]
    rfl
  · intro hq M c hM0 hM
    exact no_exact_big hq (by omega) (pI sig) M c hM0 hM
  · have := bridge sig q (by omega) (by omega) (pHi sig q / 2 ^ 63)
    rw [show Int.fdiv (q * 217706) 65536 + 1087 - (clz64 sig : Int) -
        (1 - ((pHi sig q / 2 ^ 63 : Nat) : Int)) - 1076 =
        fl q + 10 - (clz64 sig : Int) + ((pHi sig q / 2 ^ 63 : Nat) : Int) by unfold fl; omega]
    exact this

end SimdJson.Proofs.Float
