import SimdJson.Proofs.Float.General

/-!
# `elInline` returns the correctly rounded double whenever it returns one

The inline path is the general routine's first-product path for `-48 ≤ q ≤ 47`, deferring
(instead of refining) when the low 9 bits of `hi` are all ones, and deferring every possible
midpoint instead of resolving it.
-/

namespace SimdJson.Proofs.Float

open SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2

/-- `elInline` after the product. -/
def inTail (be lz hi lo upper hin : Nat) : Option Nat :=
  if hi % 512 = 511 then none
  else if lo ≤ 1 ∧ hin % 1024 = 512 then none
  else
    let m : Nat := (hin + 512) / 1024
    let e : Nat := be - lz + upper + m / 2 ^ 53
    some (m % 2 ^ 52 + e % 2048 * 2 ^ 52)

theorem elInline_eq (sig : Nat) (q : Int) (h : ¬ (q < -48 ∨ 47 < q)) :
    elInline sig q =
      inTail (fastPow5 q).2 (clz64 sig) (pP1 sig q / 2 ^ 64) (pP1 sig q % 2 ^ 64)
        (pP1 sig q / 2 ^ 64 / 2 ^ 63) (pP1 sig q / 2 ^ 64 / 2 ^ (pP1 sig q / 2 ^ 64 / 2 ^ 63)) := by
  unfold elInline
  rw [if_neg h]
  rfl

theorem inline_m (hi upper hin M : Nat) (hu : upper ≤ 1) (hhin : hin = hi / 2 ^ upper)
    (hM : M = hi / 2 ^ (upper + 9)) :
    (hin + 512) / 1024 = (M + M % 2) / 2 ∧
      (M % 2 = 1 → M * 2 ^ (upper + 9) = hi → hin % 1024 = 512) := by
  have : upper = 0 ∨ upper = 1 := by omega
  rcases this with rfl | rfl
  · rw [show (0 : Nat) + 9 = 9 from rfl] at hM ⊢
    rw [Nat.pow_zero, Nat.div_one] at hhin
    omega
  · rw [show (1 : Nat) + 9 = 10 from rfl] at hM ⊢
    rw [Nat.pow_one] at hhin
    omega

/-- **The inline tail is right**, given the window facts about the (unrefined) product. -/
theorem inTail_some {a b : Nat} (ha : 0 < a) (hb : 0 < b) (f : Int) (be lz hi lo upper hin M
    Z Y bits : Nat) (hY : 0 < Y) (hup : upper = hi / 2 ^ 63) (hM : M = hi / 2 ^ (upper + 9))
    (hhin : hin = hi / 2 ^ upper) (hlo : lo < 2 ^ 64) (hhi1 : 2 ^ 62 ≤ hi) (hhi2 : hi < 2 ^ 64)
    (h1 : (hi * 2 ^ 64 + lo) * Y < Z + Y)
    (h2 : Z < (hi * 2 ^ 64 + lo + 2 ^ 64) * Y)
    (hbe : (be : Int) = f + 1086) (hf1 : -160 ≤ f) (hf2 : f ≤ 156) (hlz : lz ≤ 63)
    (hbr : sA a (f + 10 - lz + upper) * (Y * 2 ^ (73 + upper)) =
      sB b (f + 10 - lz + upper) * Z)
    (h : inTail be lz hi lo upper hin = some bits) :
    binary64Bits a b = some bits := by
  unfold inTail at h
  split at h
  · cases h
  rename_i hnr
  split at h
  · cases h
  rename_i hdef
  simp only [Option.some.injEq] at h
  obtain ⟨hu1, hM1, hM2, hL, hU, hMG, hMK⟩ :=
    dec_window hi lo Z Y upper M hup hM hY hlo hhi1 hhi2 h1 h2 (Or.inl hnr)
  obtain ⟨hm, hmid⟩ := inline_m hi upper hin M hu1 hhin hM
  have hG : 2 ^ (73 + upper) = 2 ^ (upper + 9) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hW : 0 < Y * 2 ^ (73 + upper) := Nat.mul_pos hY (Nat.two_pow_pos _)
  have hk : f + 11 - (lz : Int) + upper - 1 = f + 10 - lz + upper := by omega
  rw [← hk] at hbr
  -- odd `M`: the exact value is above `M` unless the kernel deferred
  have hmid' : M % 2 = 1 → M * 2 ^ (upper + 9) = hi → lo = 0 → False := fun h1 h2 h3 =>
    hdef ⟨by omega, hmid h1 h2⟩
  clear hdef hmid hhin hM hup
  generalize 2 ^ (73 + upper) = G at *
  generalize 2 ^ (upper + 9) = K at *
  have hMW : M * G < hi * 2 ^ 64 + lo → M * (Y * G) < Z := by
    intro h
    have := Nat.mul_le_mul_right Y (show M * G + 1 ≤ hi * 2 ^ 64 + lo from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    have eW : M * (Y * G) = M * G * Y := by rw [Nat.mul_comm Y, Nat.mul_assoc]
    omega
  have hPeq : M * G = hi * 2 ^ 64 + lo → M * K = hi ∧ lo = 0 := by
    rw [hG, ← Nat.mul_assoc]
    intro h
    omega
  have hO : M % 2 = 1 → M * (Y * G) ≤ Z := by
    intro hodd
    refine Nat.le_of_lt (hMW (Nat.lt_of_le_of_ne hMG fun he => ?_))
    obtain ⟨h1, h2⟩ := hPeq he
    exact hmid' hodd h1 h2
  have hnt : decide (M % 2 = 1 ∧ Z = M * (Y * G)) = false := by
    apply decide_eq_false
    rintro ⟨hodd, hz⟩
    have hP : M * G = hi * 2 ^ 64 + lo := by
      refine Nat.le_antisymm hMG (Nat.le_of_not_lt fun hlt => ?_)
      have := hMW hlt
      omega
    obtain ⟨h1, h2⟩ := hPeq hP
    exact hmid' hodd h1 h2
  rw [value_of_window ha hb (f + 11 - lz + upper) M Z (Y * G) hW hbr (by omega) hM1 hM2 hL hU hO,
    hnt]
  have hr := roundM_range M false hM1 hM2
  unfold b64pack
  unfold roundM at hr ⊢
  simp only [Bool.false_eq_true, false_and, if_false] at hr ⊢
  rw [← h, if_pos (by omega)]
  congr 1
  omega

theorem fl_bounds {q : Int} (h1 : -48 ≤ q) (h2 : q ≤ 47) : -160 ≤ fl q ∧ fl q ≤ 156 := by
  unfold fl
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  omega

theorem elInline_some (sig : Nat) (q : Int) (bits : Nat) (hs0 : 0 < sig) (hs1 : sig < 2 ^ 64)
    (h : elInline sig q = some bits) :
    binary64Bits (sig * 10 ^ q.toNat) (10 ^ (-q).toNat) = some bits := by
  by_cases hr : q < -48 ∨ 47 < q
  · unfold elInline at h; rw [if_pos hr] at h; cases h
  rw [elInline_eq sig q hr] at h
  obtain ⟨hi63, hi64, hlz⟩ := norm_bounds hs0 hs1
  rw [show sig * 2 ^ clz64 sig = pI sig from rfl] at hi63 hi64
  obtain ⟨hT1, hT2⟩ := table_range (q := q) (by omega) (by omega)
  have hD := tblD_pos q
  have hthi : 2 ^ 63 ≤ powerOfFive128 q / 2 ^ 64 := by omega
  have hP1lo : 2 ^ 63 * 2 ^ 63 ≤ pP1 sig q := Nat.mul_le_mul hi63 hthi
  have hiT : pI sig * powerOfFive128 q < 2 ^ 64 * 2 ^ 128 := Nat.mul_lt_mul'' hi64 hT2
  have hu := prod_unrefined (pI sig) (powerOfFive128 q) hi64
  rw [show pI sig * (powerOfFive128 q / 2 ^ 64) = pP1 sig q from rfl] at hu
  have hPeq : pP1 sig q / 2 ^ 64 * 2 ^ 64 + pP1 sig q % 2 ^ 64 = pP1 sig q :=
    Nat.div_add_mod' _ _
  rw [← hPeq] at hu
  have hw := prod_window q (by omega) hi64 hD (by omega) (fun h => tbl_nonneg h)
    (fun h => tbl_neg h) hu.1 hu.2
  have hP128 : pP1 sig q < 2 ^ 128 := by omega
  have hhi := hi_range (pP1 sig q / 2 ^ 64) (pP1 sig q % 2 ^ 64) (by rw [hPeq]; exact hP1lo)
    (by rw [hPeq]; exact hP128) (Nat.mod_lt _ (by decide))
  have hfl := fl_bounds (q := q) (by omega) (by omega)
  have hbe : (((fastPow5 q).2 : Nat) : Int) = fl q + 1086 := by
    unfold fastPow5 fl
    rw [Int.mul_comm]
    have := hfl
    unfold fl at this
    simp only
    omega
  have ha : 0 < sig * 10 ^ q.toNat := Nat.mul_pos hs0 (Nat.pow_pos (by decide))
  have hb : 0 < 10 ^ (-q).toNat := Nat.pow_pos (by decide)
  exact inTail_some ha hb (fl q) _ _ _ _ _ _ _ (pI sig * tblN q) (tblD q * 2 ^ 64) bits
    (Nat.mul_pos hD (Nat.two_pow_pos _)) rfl rfl rfl (Nat.mod_lt _ (by decide)) hhi.1 hhi.2
    hw.1 hw.2.2 hbe hfl.1 hfl.2 hlz (bridge sig q (by omega) (by omega) _) h

end SimdJson.Proofs.Float
