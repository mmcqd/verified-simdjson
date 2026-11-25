import SimdJson.Proofs.Fb.Chunk

/-!
# Exact fallback: capacity facts (values stay below `2^2816`)

Closed numeric facts by `decide +kernel`; the rest from the bounds the code has checked
(`1 ≤ len ≤ 769`, `-325 ≤ sci = fe + len - 1 ≤ 309`).
-/

namespace SimdJson.Stage2

theorem fb_cap_10_769 : 10 ^ 769 < 2 ^ 2555 := by decide +kernel
theorem fb_cap_5_1093 : 5 ^ 1093 < 2 ^ 2538 := by decide +kernel
theorem fb_cap_10_310 : 10 ^ 310 < 2 ^ 1030 := by decide +kernel

/-- The exponent range after the `sci` checks. -/
theorem fb_fe_range (len : Nat) (fe : Int) (h1 : 1 ≤ len) (h2 : len ≤ 769)
    (hs1 : -325 ≤ fe + len - 1) (hs2 : fe + len - 1 ≤ 309) : -1093 ≤ fe ∧ fe ≤ 309 := by
  omega

/-- `N = n · 5^e` for `e > 0` (`n < 10^len`, `len + e ≤ 310`): below `2^1030`. -/
theorem fb_capN (n len : Nat) (fe : Int) (hn : n < 10 ^ len)
    (hs2 : fe + len - 1 ≤ 309) (hfe : 0 ≤ fe) : n * 5 ^ fe.toNat < 2 ^ 1030 := by
  have h1 : n * 5 ^ fe.toNat < 10 ^ len * 5 ^ fe.toNat :=
    Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by omega))
  have h2 : 10 ^ len * 5 ^ fe.toNat ≤ 10 ^ len * 10 ^ fe.toNat :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h3 : 10 ^ len * 10 ^ fe.toNat ≤ 10 ^ 310 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := fb_cap_10_310
  omega

/-- `D = 5^-e` for `e ≥ -1093`: below `2^2538`. -/
theorem fb_capD (fe : Int) (hfe : -1093 ≤ fe) : 5 ^ (-fe).toNat < 2 ^ 2538 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) fb_cap_5_1093

theorem fb_cap_lt (x k : Nat) (h : x < 2 ^ k) (hk : k ≤ 2816) : x < 2 ^ 2816 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hk)

end SimdJson.Stage2
