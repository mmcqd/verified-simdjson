import SimdJson.Proofs.Fb.Capacity
import SimdJson.Model.Stage2Number

/-!
# The exact fallback's long division: arithmetic

`bigRound n fe` (`Model/Stage2Number.lean`) restated through named pieces (`frEb`, `frExp2`,
`frK`, `frN'`, `frD'`, `frQ`, `frPack`), and the facts the machine proof needs: the values the
code builds stay below `2^2816`, `N' < D' · 2^53` (53 quotient bits suffice), and the bracket
`2^eb ≤ N / D · 2^fe < 2^(eb+1)` behind it.

Comparisons of `x · 2^e` with an integer `e` go through `frS x e = x · 2^(e + 4096)`.
-/

namespace SimdJson.Stage2

open SimdJson.Format.Stage2Tables (bitLength)
open SimdJson.Model.Stage2 (bigRound)

/-- The hypotheses of `FbRoundStatement` on `n` and `fe`. -/
structure FrHyp (n : Nat) (fe : Int) : Prop where
  pos : 0 < n
  lt : n < 10 ^ 769
  fe1 : -1093 ≤ fe
  fe2 : fe ≤ 309
  val : n * 10 ^ fe.toNat < 10 ^ 310 * 10 ^ (-fe).toNat

def frNv (n : Nat) (fe : Int) : Nat := n * 5 ^ fe.toNat
def frDv (fe : Int) : Nat := 5 ^ (-fe).toNat
/-- `s = bn - bd`. -/
def frS0 (n : Nat) (fe : Int) : Int := (bitLength (frNv n fe) : Int) - (bitLength (frDv fe) : Int)
def frBelow (n : Nat) (fe : Int) : Bool :=
  if 0 ≤ frS0 n fe then frNv n fe < frDv fe * 2 ^ (frS0 n fe).toNat
  else frNv n fe * 2 ^ (-frS0 n fe).toNat < frDv fe
def frEb (n : Nat) (fe : Int) : Int := frS0 n fe + fe - (if frBelow n fe then 1 else 0)
def frExp2 (n : Nat) (fe : Int) : Int :=
  if frEb n fe - 52 < -1074 then -1074 else frEb n fe - 52
def frK (n : Nat) (fe : Int) : Int := fe - frExp2 n fe
def frN' (n : Nat) (fe : Int) : Nat := frNv n fe * 2 ^ (frK n fe).toNat
def frD' (n : Nat) (fe : Int) : Nat := frDv fe * 2 ^ (-frK n fe).toNat

/-- Round half to even. -/
def frQ (q0 rem d : Nat) : Nat :=
  if d < 2 * rem ∨ (2 * rem = d ∧ q0 % 2 = 1) then q0 + 1 else q0

/-- Carry, subnormal, normal. -/
def frPack (q : Nat) (exp2 : Int) : Option Nat :=
  if 2 ^ 53 ≤ q then
    (if 2046 < exp2 + 1 + 1075 then none else some ((exp2 + 1 + 1075).toNat * 2 ^ 52))
  else if exp2 = -1074 ∧ q < 2 ^ 52 then some q
  else if 2046 < exp2 + 1075 then none
  else some (q % 2 ^ 52 + (exp2 + 1075).toNat * 2 ^ 52)

theorem fr_bigRound (n : Nat) (fe : Int) :
    bigRound n fe =
      if 1023 < frEb n fe then none
      else if frEb n fe < -1075 then some 0
      else frPack (frQ (frN' n fe / frD' n fe) (frN' n fe % frD' n fe) (frD' n fe))
        (frExp2 n fe) := rfl

/-! ## Scaled comparisons -/

def frS (x : Nat) (e : Int) : Nat := x * 2 ^ (e + 4096).toNat

theorem frS_eq (x : Nat) (e : Int) (a p q : Nat) (h : e + 4096 + p = a + q) (he : -4096 ≤ e) :
    frS x e * 2 ^ p = x * 2 ^ a * 2 ^ q := by
  unfold frS
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    show (e + 4096).toNat + p = a + q by omega]

theorem frS_lt_iff (x y a b : Nat) (e f : Int) (h : e - f = a - b) (he : -4096 ≤ e)
    (hf : -4096 ≤ f) : frS x e < frS y f ↔ x * 2 ^ a < y * 2 ^ b := by
  by_cases hc : (a : Int) ≤ e + 4096
  · have h1 := frS_eq x e a 0 (e + 4096 - a).toNat (by omega) he
    have h2 := frS_eq y f b 0 (e + 4096 - a).toNat (by omega) hf
    simp only [Nat.pow_zero, Nat.mul_one] at h1 h2
    rw [h1, h2]; exact Nat.mul_lt_mul_right (Nat.two_pow_pos _)
  · have h1 := frS_eq x e a (a - (e + 4096)).toNat 0 (by omega) he
    have h2 := frS_eq y f b (a - (e + 4096)).toNat 0 (by omega) hf
    simp only [Nat.pow_zero, Nat.mul_one] at h1 h2
    rw [← Nat.mul_lt_mul_right (Nat.two_pow_pos (a - (e + 4096)).toNat), h1, h2]

theorem frS_le_iff (x y a b : Nat) (e f : Int) (h : e - f = a - b) (he : -4096 ≤ e)
    (hf : -4096 ≤ f) : frS x e ≤ frS y f ↔ x * 2 ^ a ≤ y * 2 ^ b := by
  have := frS_lt_iff y x b a f e (by omega) hf he
  constructor
  · intro h1; exact Nat.not_lt.mp (fun h2 => Nat.not_lt.mpr h1 (this.mpr h2))
  · intro h1; exact Nat.not_lt.mp (fun h2 => Nat.not_lt.mpr h1 (this.mp h2))

theorem frS_mono (x : Nat) (e f : Int) (h : e ≤ f) (_he : -4096 ≤ e) : frS x e ≤ frS x f :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem frS_shift_lt (x y : Nat) (e f d : Int) (h : frS x e < frS y f) (he : -4096 ≤ e)
    (hf : -4096 ≤ f) (hed : -4096 ≤ e + d) (hfd : -4096 ≤ f + d) :
    frS x (e + d) < frS y (f + d) := by
  rw [frS_lt_iff x y (e + 4096).toNat (f + 4096).toNat (e + d) (f + d) (by omega) hed hfd]
  exact h

theorem frS_shift_le (x y : Nat) (e f d : Int) (h : frS x e ≤ frS y f) (he : -4096 ≤ e)
    (hf : -4096 ≤ f) (hed : -4096 ≤ e + d) (hfd : -4096 ≤ f + d) :
    frS x (e + d) ≤ frS y (f + d) := by
  rw [frS_le_iff x y (e + 4096).toNat (f + 4096).toNat (e + d) (f + d) (by omega) hed hfd]
  exact h

/-! ## Bit lengths -/

theorem fr_bl (x : Nat) (h : 0 < x) : 2 ^ (bitLength x - 1) ≤ x ∧ x < 2 ^ bitLength x := by
  unfold bitLength
  simp only [Nat.add_sub_cancel]
  exact ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

theorem fr_bl_le (x k : Nat) (h : 0 < x) (hk : x < 2 ^ k) : bitLength x ≤ k := by
  unfold bitLength
  have := (Nat.log2_lt (by omega)).2 hk
  omega

theorem fr_bl_pos (x : Nat) : 1 ≤ bitLength x := by unfold bitLength; omega

theorem fr_mul_pow_lt {x c e f : Nat} (hx : x < 2 ^ c) (h : c + e = f) : x * 2 ^ e < 2 ^ f := by
  rw [← h, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)

theorem fr_pow_le_mul {x c e f : Nat} (hx : 2 ^ c ≤ x) (h : c + e = f) : 2 ^ f ≤ x * 2 ^ e := by
  rw [← h, Nat.pow_add]; exact Nat.mul_le_mul_right _ hx

theorem fr_pow_mono {k m : Nat} (h : k ≤ m) : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h

/-! ## The values -/

theorem fr_Nv_pos {n : Nat} {fe : Int} (H : FrHyp n fe) : 0 < frNv n fe :=
  Nat.mul_pos H.pos (Nat.pow_pos (by omega))

theorem fr_Dv_pos (fe : Int) : 0 < frDv fe := Nat.pow_pos (by omega)

theorem fr_Nv_lt {n : Nat} {fe : Int} (H : FrHyp n fe) : frNv n fe < 2 ^ 2555 := by
  unfold frNv
  by_cases h : 0 ≤ fe
  · have h0 : (-fe).toNat = 0 := by omega
    have hv := H.val
    rw [h0, Nat.pow_zero, Nat.mul_one] at hv
    have h2 : n * 5 ^ fe.toNat ≤ n * 10 ^ fe.toNat :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have h3 := fb_cap_10_310
    have h4 : (2 : Nat) ^ 1030 ≤ 2 ^ 2555 := fr_pow_mono (by omega)
    omega
  · rw [show fe.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    have := fb_cap_10_769
    have := H.lt
    omega

theorem fr_Dv_lt {n : Nat} {fe : Int} (H : FrHyp n fe) : frDv fe < 2 ^ 2538 := fb_capD fe H.fe1

theorem fr_bn {n : Nat} {fe : Int} (H : FrHyp n fe) :
    1 ≤ bitLength (frNv n fe) ∧ bitLength (frNv n fe) ≤ 2555 :=
  ⟨fr_bl_pos _, fr_bl_le _ _ (fr_Nv_pos H) (fr_Nv_lt H)⟩

theorem fr_bd {n : Nat} {fe : Int} (H : FrHyp n fe) :
    1 ≤ bitLength (frDv fe) ∧ bitLength (frDv fe) ≤ 2538 :=
  ⟨fr_bl_pos _, fr_bl_le _ _ (fr_Dv_pos fe) (fr_Dv_lt H)⟩

theorem fr_S0_range {n : Nat} {fe : Int} (H : FrHyp n fe) :
    -2537 ≤ frS0 n fe ∧ frS0 n fe ≤ 2554 := by
  have := fr_bn H; have := fr_bd H; unfold frS0; omega

theorem fr_eb_range {n : Nat} {fe : Int} (H : FrHyp n fe) :
    -3631 ≤ frEb n fe ∧ frEb n fe ≤ 2863 := by
  have := fr_S0_range H; have := H.fe1; have := H.fe2
  unfold frEb; split <;> omega

/-- The operand of the first comparison, `s ≥ 0`: `D · 2^s < 2^bn`. -/
theorem fr_cmp_cap_pos {n : Nat} {fe : Int} (H : FrHyp n fe) (h : 0 ≤ frS0 n fe) :
    frDv fe * 2 ^ (frS0 n fe).toNat < 2 ^ 2555 := by
  have hD := (fr_bl _ (fr_Dv_pos fe)).2
  have := fr_bn H
  refine Nat.lt_of_lt_of_le (fr_mul_pow_lt hD (f := bitLength (frNv n fe)) ?_) (fr_pow_mono (by omega))
  unfold frS0 at h ⊢; omega

/-- `s < 0`: `N · 2^(-s) < 2^bd`. -/
theorem fr_cmp_cap_neg {n : Nat} {fe : Int} (H : FrHyp n fe) (h : frS0 n fe < 0) :
    frNv n fe * 2 ^ (-frS0 n fe).toNat < 2 ^ 2538 := by
  have hN := (fr_bl _ (fr_Nv_pos H)).2
  have := fr_bd H
  refine Nat.lt_of_lt_of_le (fr_mul_pow_lt hN (f := bitLength (frDv fe)) ?_) (fr_pow_mono (by omega))
  unfold frS0 at h ⊢; omega

/-- **The bracket**: with `u = eb - fe`, `D · 2^u ≤ N < D · 2^(u+1)`. -/
theorem fr_bracket {n : Nat} {fe : Int} (H : FrHyp n fe) :
    frS (frDv fe) (frEb n fe - fe) ≤ frS (frNv n fe) 0 ∧
    frS (frNv n fe) 0 < frS (frDv fe) (frEb n fe - fe + 1) := by
  have hN := fr_bl _ (fr_Nv_pos H)
  have hD := fr_bl _ (fr_Dv_pos fe)
  have hbn := fr_bn H
  have hbd := fr_bd H
  unfold frEb frBelow frS0
  generalize bitLength (frNv n fe) = bn at *
  generalize bitLength (frDv fe) = bd at *
  generalize frNv n fe = N at *
  generalize frDv fe = D at *
  by_cases hs : (0 : Int) ≤ (bn : Int) - (bd : Int)
  · have ht : ((bn : Int) - (bd : Int)).toNat = bn - bd := by omega
    simp only [hs, if_true, ht]
    by_cases hb : N < D * 2 ^ (bn - bd)
    · simp only [hb, decide_true, if_true]
      constructor
      · by_cases ht1 : 1 ≤ bn - bd
        · rw [frS_le_iff D N (bn - bd - 1) 0 _ 0 (by omega) (by omega) (by omega)]
          have := fr_mul_pow_lt hD.2 (e := bn - bd - 1) (f := bn - 1) (by omega)
          rw [Nat.pow_zero, Nat.mul_one]; omega
        · rw [frS_le_iff D N 0 1 _ 0 (by omega) (by omega) (by omega)]
          have := fr_pow_le_mul hN.1 (e := 1) (f := bd) (by omega)
          rw [Nat.pow_zero, Nat.mul_one]; omega
      · rw [frS_lt_iff N D 0 (bn - bd) 0 _ (by omega) (by omega) (by omega)]
        rw [Nat.pow_zero, Nat.mul_one]; exact hb
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      constructor
      · rw [frS_le_iff D N (bn - bd) 0 _ 0 (by omega) (by omega) (by omega)]
        rw [Nat.pow_zero, Nat.mul_one]; omega
      · rw [frS_lt_iff N D 0 (bn - bd + 1) 0 _ (by omega) (by omega) (by omega)]
        have := fr_pow_le_mul hD.1 (e := bn - bd + 1) (f := bn) (by omega)
        rw [Nat.pow_zero, Nat.mul_one]; omega
  · have ht : (-((bn : Int) - (bd : Int))).toNat = bd - bn := by omega
    simp only [hs, if_false, ht]
    by_cases hb : N * 2 ^ (bd - bn) < D
    · simp only [hb, decide_true, if_true]
      constructor
      · rw [frS_le_iff D N 0 (bd - bn + 1) _ 0 (by omega) (by omega) (by omega)]
        have := fr_pow_le_mul hN.1 (e := bd - bn + 1) (f := bd) (by omega)
        rw [Nat.pow_zero, Nat.mul_one]; omega
      · rw [frS_lt_iff N D (bd - bn) 0 0 _ (by omega) (by omega) (by omega)]
        rw [Nat.pow_zero, Nat.mul_one]; exact hb
    · simp only [hb, decide_false, Bool.false_eq_true, if_false]
      constructor
      · rw [frS_le_iff D N 0 (bd - bn) _ 0 (by omega) (by omega) (by omega)]
        rw [Nat.pow_zero, Nat.mul_one]; omega
      · rw [frS_lt_iff N D (bd - bn) 1 0 _ (by omega) (by omega) (by omega)]
        have h1 := fr_mul_pow_lt hN.2 (e := bd - bn) (f := bd) (by omega)
        have h2 := fr_pow_le_mul hD.1 (e := 1) (f := bd) (by omega)
        omega

/-! ## After the two exits (`-1075 ≤ eb ≤ 1023`) -/

theorem fr_exp2_range {n : Nat} {fe : Int} (h1 : -1075 ≤ frEb n fe) (h2 : frEb n fe ≤ 1023) :
    -1074 ≤ frExp2 n fe ∧ frExp2 n fe ≤ 971 ∧ frEb n fe - 52 ≤ frExp2 n fe := by
  unfold frExp2; split <;> omega

theorem fr_k_range {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : -2064 ≤ frK n fe ∧ frK n fe ≤ 1383 := by
  have := fr_exp2_range h1 h2; have := H.fe1; have := H.fe2
  unfold frK; omega

/-- **53 quotient bits suffice**: `N' < D' · 2^53`. -/
theorem fr_div_lt {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : frN' n fe < frD' n fe * 2 ^ 53 := by
  have hup := (fr_bracket H).2
  have he := fr_exp2_range h1 h2
  have hk := fr_k_range H h1 h2
  have := H.fe1; have := H.fe2
  have hk' : frEb n fe - fe + 1 + frK n fe ≤ 53 := by unfold frK; omega
  have h3 := frS_shift_lt _ _ 0 (frEb n fe - fe + 1) (frK n fe) hup (by omega) (by omega)
    (by omega) (by omega)
  have h4 := frS_mono (frDv fe) _ 53 hk' (by omega)
  have h5 := Nat.lt_of_lt_of_le h3 h4
  rw [frS_lt_iff _ _ (frK n fe).toNat ((-frK n fe).toNat + 53) _ _ (by omega) (by omega)
    (by omega)] at h5
  unfold frN' frD'
  rw [Nat.mul_assoc, ← Nat.pow_add]
  simpa using h5

/-- Without the clamp to `-1074`: `D' · 2^52 ≤ N'`. -/
theorem fr_div_ge {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) (hc : ¬ frEb n fe - 52 < -1074) :
    frD' n fe * 2 ^ 52 ≤ frN' n fe := by
  have hlo := (fr_bracket H).1
  have hk := fr_k_range H h1 h2
  have := H.fe1; have := H.fe2
  have hk' : frEb n fe - fe + frK n fe = 52 := by unfold frK frExp2; simp only [hc, if_false]; omega
  have h3 := frS_shift_le _ _ (frEb n fe - fe) 0 (frK n fe) hlo (by omega) (by omega)
    (by omega) (by omega)
  rw [hk', frS_le_iff _ _ ((-frK n fe).toNat + 52) (frK n fe).toNat _ _ (by omega) (by omega)
    (by omega)] at h3
  unfold frN' frD'
  rw [Nat.mul_assoc, ← Nat.pow_add]
  simpa using h3

theorem fr_D'_pos {n : Nat} {fe : Int} : 0 < frD' n fe :=
  Nat.mul_pos (fr_Dv_pos fe) (Nat.two_pow_pos _)

/-- `T = D' · 2^52` fits. -/
theorem fr_T_lt {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : frD' n fe * 2 ^ 52 < 2 ^ 2610 := by
  have hD := fr_Dv_lt H
  have hN := fr_Nv_lt H
  have hk := fr_k_range H h1 h2
  have := H.fe1; have := H.fe2
  by_cases hk0 : 0 ≤ frK n fe
  · unfold frD'
    rw [show (-frK n fe).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_of_lt_of_le (fr_mul_pow_lt hD (f := 2590) (by omega)) (fr_pow_mono (by omega))
  by_cases hc : frEb n fe - 52 < -1074
  · have hk2 : frK n fe = fe + 1074 := by unfold frK frExp2; simp only [hc, if_true]; omega
    unfold frD'
    rw [Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le (fr_mul_pow_lt hD (f := 2538 + ((-frK n fe).toNat + 52)) rfl)
      (fr_pow_mono (by omega))
  · have h3 := fr_div_ge H h1 h2 hc
    have h4 : frN' n fe = frNv n fe := by
      unfold frN'; rw [show (frK n fe).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one]
    have h5 : (2 : Nat) ^ 2555 ≤ 2 ^ 2610 := fr_pow_mono (by omega)
    omega

/-- `N'` fits. -/
theorem fr_N'_lt {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : frN' n fe < 2 ^ 2611 := by
  have hT := fr_T_lt H h1 h2
  have hd := fr_div_lt H h1 h2
  have e : frD' n fe * 2 ^ 53 = frD' n fe * 2 ^ 52 * 2 := by
    rw [Nat.mul_assoc, ← Nat.pow_succ]
  have e2 : (2 : Nat) ^ 2611 = 2 ^ 2610 * 2 := Nat.pow_succ 2 2610
  omega

/-! ## Quotient and remainder -/

theorem fr_q0_lt {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : frN' n fe / frD' n fe < 2 ^ 53 :=
  (Nat.div_lt_iff_lt_mul fr_D'_pos).2 (by rw [Nat.mul_comm]; exact fr_div_lt H h1 h2)

theorem frQ_le (q0 rem d : Nat) : frQ q0 rem d ≤ q0 + 1 := by
  unfold frQ; split <;> omega

/-- `2 · rem` fits. -/
theorem fr_rem2_lt {n : Nat} {fe : Int} (H : FrHyp n fe) (h1 : -1075 ≤ frEb n fe)
    (h2 : frEb n fe ≤ 1023) : 2 * (frN' n fe % frD' n fe) < 2 ^ 2610 := by
  have hT := fr_T_lt H h1 h2
  have hr := Nat.mod_lt (frN' n fe) (fr_D'_pos (n := n) (fe := fe))
  have : frD' n fe * 2 ≤ frD' n fe * 2 ^ 52 := Nat.mul_le_mul_left _ (by decide)
  omega

end SimdJson.Stage2
