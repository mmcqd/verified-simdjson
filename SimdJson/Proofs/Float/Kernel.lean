import SimdJson.Proofs.Float.Round
import SimdJson.Proofs.Float.Tables

/-!
# The kernel's Eisel–Lemire arithmetic decides the rounding correctly

Notation: `w = sig`, `lz = clz64 w`, `i = w · 2^lz ∈ [2^63, 2^64)`, `T = powerOfFive128 q`. The
exact value `w · 10^q`, scaled, is `Z / Y` with `Z = i · tblN q`, `Y = tblD q · 2^64`: the
128-bit product `P = hi · 2^64 + lo` the kernel computes satisfies `P - 1 < Z/Y < P + 2^64`
(and `< P + 2` after refinement, `≥ P` for `q ≥ 0`, `= P` for `0 ≤ q ≤ 23`). From this window
the kernel's 54-bit truncation `M = hi / 2^(upper + 9)` determines the rounding
(`value_of_window` + `binary64Bits_of_trunc`).
-/

namespace SimdJson.Proofs.Float

open SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2

/-! ## The normalized significand -/

theorem norm_bounds {w : Nat} (h0 : 0 < w) (h1 : w < 2 ^ 64) :
    2 ^ 63 ≤ w * 2 ^ clz64 w ∧ w * 2 ^ clz64 w < 2 ^ 64 ∧ clz64 w ≤ 63 := by
  have hl : w.log2 < 64 := (Nat.log2_lt (by omega)).2 h1
  obtain ⟨a1, a2⟩ := log2_bounds h0
  unfold clz64
  refine ⟨?_, ?_, by omega⟩
  · calc 2 ^ 63 = 2 ^ w.log2 * 2 ^ (63 - w.log2) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ w * 2 ^ (63 - w.log2) := Nat.mul_le_mul_right _ a1
  · calc w * 2 ^ (63 - w.log2) < 2 ^ (w.log2 + 1) * 2 ^ (63 - w.log2) :=
          Nat.mul_lt_mul_of_pos_right a2 (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega

/-! ## The 128-bit products -/

theorem prod_split (i T : Nat) : i * T = i * (T / 2 ^ 64) * 2 ^ 64 + i * (T % 2 ^ 64) := by
  conv => lhs; rw [← Nat.div_add_mod' T (2 ^ 64)]
  rw [Nat.mul_add, Nat.mul_assoc]

/-- The first product alone: `P = i · thi`. -/
theorem prod_unrefined (i T : Nat) (hi64 : i < 2 ^ 64) :
    i * (T / 2 ^ 64) * 2 ^ 64 ≤ i * T ∧ i * T + i ≤ (i * (T / 2 ^ 64) + 2 ^ 64) * 2 ^ 64 := by
  have e := prod_split i T
  have f : i * (T % 2 ^ 64 + 1) ≤ i * 2 ^ 64 :=
    Nat.mul_le_mul_left i (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.mul_add, Nat.mul_one] at f
  rw [Nat.add_mul]
  omega

/-- Both products: `P = i · thi + ⌊i · tlo / 2^64⌋ = ⌊i · T / 2^64⌋`. -/
theorem prod_refined (i T : Nat) (hi64 : i < 2 ^ 64) :
    (i * (T / 2 ^ 64) + i * (T % 2 ^ 64) / 2 ^ 64) * 2 ^ 64 ≤ i * T ∧
      i * T + i ≤ (i * (T / 2 ^ 64) + i * (T % 2 ^ 64) / 2 ^ 64 + 2) * 2 ^ 64 := by
  have e := prod_split i T
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-- From bounds on the product `i · T` to bounds on the exact scaled value `Z / Y`. -/
theorem prod_window {i T D N P X : Nat} (q : Int) (hi0 : 0 < i) (hi64 : i < 2 ^ 64) (hD : 0 < D)
    (hT : 1 ≤ T) (hpos : 0 ≤ q → T * D ≤ N ∧ N < (T + 1) * D)
    (hneg : q < 0 → (T - 1) * D ≤ N ∧ N < T * D)
    (hP : P * 2 ^ 64 ≤ i * T) (hX : i * T + i ≤ X * 2 ^ 64) :
    P * (D * 2 ^ 64) < i * N + D * 2 ^ 64 ∧ (0 ≤ q → P * (D * 2 ^ 64) ≤ i * N) ∧
      i * N < X * (D * 2 ^ 64) := by
  have e1 : P * (D * 2 ^ 64) = (P * 2 ^ 64) * D := by rw [Nat.mul_comm D, Nat.mul_assoc]
  have e2 : X * (D * 2 ^ 64) = (X * 2 ^ 64) * D := by rw [Nat.mul_comm D, Nat.mul_assoc]
  have f1 : (P * 2 ^ 64) * D ≤ (i * T) * D := Nat.mul_le_mul_right D hP
  have f2 : (i * T + i) * D ≤ (X * 2 ^ 64) * D := Nat.mul_le_mul_right D hX
  have e3 : (i * T + i) * D = i * T * D + i * D := Nat.add_mul _ _ _
  have f3 : i * D < 2 ^ 64 * D := Nat.mul_lt_mul_of_pos_right hi64 hD
  have e4 : 2 ^ 64 * D = D * 2 ^ 64 := Nat.mul_comm _ _
  have e6 : i * (T * D) = i * T * D := (Nat.mul_assoc _ _ _).symm
  rcases Int.lt_or_le q 0 with hq | hq
  · obtain ⟨n1, n2⟩ := hneg hq
    have g1 : i * ((T - 1) * D) ≤ i * N := Nat.mul_le_mul_left i n1
    have g2 : i * N < i * (T * D) := Nat.mul_lt_mul_of_pos_left n2 hi0
    have e5 : i * ((T - 1) * D) = i * T * D - i * D := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_assoc]
    have g3 : i * D ≤ i * T * D :=
      Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right i (by omega))
    refine ⟨by omega, fun h => absurd h (by omega), by omega⟩
  · obtain ⟨n1, n2⟩ := hpos hq
    have g1 : i * (T * D) ≤ i * N := Nat.mul_le_mul_left i n1
    have g2 : i * N < i * ((T + 1) * D) := Nat.mul_lt_mul_of_pos_left n2 hi0
    have e5 : i * ((T + 1) * D) = i * T * D + i * D := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    refine ⟨by omega, fun _ => by omega, by omega⟩

/-! ## The 54-bit truncation and its window -/

theorem dec_aux (hi lo Z Y M K : Nat) (hY : 0 < Y) (hK : 4 ≤ K) (hM1 : 1 ≤ M)
    (hMK : M * K ≤ hi) (hlo : lo < 2 ^ 64)
    (h1 : (hi * 2 ^ 64 + lo) * Y < Z + Y) (h2 : Z < (hi * 2 ^ 64 + lo + 2 ^ 64) * Y)
    (hc : hi + 2 ≤ (M + 1) * K ∨ (hi + 1 ≤ (M + 1) * K ∧ Z < (hi * 2 ^ 64 + 2 ^ 64) * Y)) :
    (4 * M - 1) * (Y * (2 ^ 64 * K)) < 4 * Z ∧ Z < (M + 1) * (Y * (2 ^ 64 * K)) ∧
      M * (2 ^ 64 * K) ≤ hi * 2 ^ 64 + lo := by
  have e1 : (hi * 2 ^ 64 + lo) * Y = 2 ^ 64 * (hi * Y) + lo * Y := by
    rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm (2 ^ 64)]
  have e2a : (4 * M - 1) * (Y * (2 ^ 64 * K)) =
      4 * M * (Y * (2 ^ 64 * K)) - Y * (2 ^ 64 * K) := by rw [Nat.sub_mul, Nat.one_mul]
  have e2b : 4 * M * (Y * (2 ^ 64 * K)) = 2 ^ 64 * (4 * (M * K * Y)) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have e2c : Y * (2 ^ 64 * K) = 2 ^ 64 * (K * Y) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have e3 : (M + 1) * (Y * (2 ^ 64 * K)) = 2 ^ 64 * (M * K * Y) + 2 ^ 64 * (K * Y) := by
    rw [Nat.add_mul, Nat.one_mul, e2c]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have e4 : M * (2 ^ 64 * K) = 2 ^ 64 * (M * K) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have e5 : (hi * 2 ^ 64 + lo + 2 ^ 64) * Y = 2 ^ 64 * (hi * Y) + lo * Y + 2 ^ 64 * Y := by
    rw [Nat.add_mul, e1]
  have e6 : (hi * 2 ^ 64 + 2 ^ 64) * Y = 2 ^ 64 * (hi * Y) + 2 ^ 64 * Y := by
    rw [Nat.add_mul, Nat.mul_right_comm, Nat.mul_comm (2 ^ 64) (hi * Y)]
  have f1 : M * K * Y ≤ hi * Y := Nat.mul_le_mul_right Y hMK
  have f2 : 4 * Y ≤ K * Y := Nat.mul_le_mul_right Y hK
  have f3 : 1 * (K * Y) ≤ M * (K * Y) := Nat.mul_le_mul_right _ hM1
  rw [Nat.one_mul, ← Nat.mul_assoc] at f3
  have f4 : lo * Y ≤ 2 ^ 64 * Y := Nat.mul_le_mul_right Y (Nat.le_of_lt hlo)
  have g : ∀ c, hi + c ≤ (M + 1) * K → hi * Y + c * Y ≤ M * K * Y + K * Y := fun c h => by
    have := Nat.mul_le_mul_right Y h
    rwa [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
  rw [e2a, e2b, e3, e2c, e4]
  rw [e1] at h1
  refine ⟨by omega, ?_, by omega⟩
  rcases hc with hc | ⟨hc, hc'⟩
  · have := g 2 hc
    rw [e5] at h2
    omega
  · have := g 1 hc
    rw [e6] at hc'
    omega

/-- The kernel's `upper`, `m54`: the window `M - 1/4 < Z / (Y · 2^(73+upper)) < M + 1`. -/
theorem dec_window (hi lo Z Y upper M : Nat) (hup : upper = hi / 2 ^ 63)
    (hM : M = hi / 2 ^ (upper + 9)) (hY : 0 < Y) (hlo : lo < 2 ^ 64) (hhi1 : 2 ^ 62 ≤ hi)
    (hhi2 : hi < 2 ^ 64)
    (h1 : (hi * 2 ^ 64 + lo) * Y < Z + Y) (h2 : Z < (hi * 2 ^ 64 + lo + 2 ^ 64) * Y)
    (hc : hi % 512 ≠ 511 ∨ Z < (hi * 2 ^ 64 + 2 ^ 64) * Y) :
    upper ≤ 1 ∧ 2 ^ 53 ≤ M ∧ M < 2 ^ 54 ∧
      (4 * M - 1) * (Y * 2 ^ (73 + upper)) < 4 * Z ∧ Z < (M + 1) * (Y * 2 ^ (73 + upper)) ∧
      M * 2 ^ (73 + upper) ≤ hi * 2 ^ 64 + lo ∧ M * 2 ^ (upper + 9) ≤ hi := by
  have hG : 2 ^ (73 + upper) = 2 ^ 64 * 2 ^ (upper + 9) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hK : upper ≤ 1 ∧ 2 ^ 53 ≤ M ∧ M < 2 ^ 54 ∧ M * 2 ^ (upper + 9) ≤ hi ∧
      (hi % 512 ≠ 511 → hi + 2 ≤ (M + 1) * 2 ^ (upper + 9)) ∧
      hi + 1 ≤ (M + 1) * 2 ^ (upper + 9) ∧ 4 ≤ 2 ^ (upper + 9) := by
    have : upper = 0 ∨ upper = 1 := by omega
    rcases this with rfl | rfl
    · rw [show (0 : Nat) + 9 = 9 from rfl] at hM ⊢
      omega
    · rw [show (1 : Nat) + 9 = 10 from rfl] at hM ⊢
      omega
  obtain ⟨hu, hM1, hM2, hMK, hK2, hK1, hK4⟩ := hK
  have hc' : hi + 2 ≤ (M + 1) * 2 ^ (upper + 9) ∨
      (hi + 1 ≤ (M + 1) * 2 ^ (upper + 9) ∧ Z < (hi * 2 ^ 64 + 2 ^ 64) * Y) := by
    rcases hc with hc | hc
    · exact Or.inl (hK2 hc)
    · exact Or.inr ⟨hK1, hc⟩
  have := dec_aux hi lo Z Y M (2 ^ (upper + 9)) hY hK4 (by omega) hMK hlo h1 h2 hc'
  rw [hG]
  exact ⟨hu, hM1, hM2, this.1, this.2.1, this.2.2, hMK⟩

/-- `binary64Bits` from the window, the value `a / b / 2^(k-1)` being `Z / W`. -/
theorem value_of_window {a b : Nat} (ha : 0 < a) (hb : 0 < b) (k : Int) (M Z W : Nat)
    (hW : 0 < W) (hx : sA a (k - 1) * W = sB b (k - 1) * Z)
    (hk : -1074 ≤ k) (hM1 : 2 ^ 53 ≤ M) (hM2 : M < 2 ^ 54)
    (hL : (4 * M - 1) * W < 4 * Z) (hU : Z < (M + 1) * W) (hO : M % 2 = 1 → M * W ≤ Z) :
    binary64Bits a b = b64pack k (roundM M (decide (M % 2 = 1 ∧ Z = M * W))) := by
  have hBu := sB_pos hb (k - 1)
  have hx' : Z * sB b (k - 1) = W * sA a (k - 1) := by
    rw [Nat.mul_comm Z, Nat.mul_comm W, hx]
  have hpos : 0 < sA a (k - 1) := by
    have : 0 < sB b (k - 1) * Z := by
      rw [← hx]; refine Nat.mul_pos ?_ hW
      exact Nat.mul_pos ha (Nat.two_pow_pos _)
    exact Nat.mul_pos ha (Nat.two_pow_pos _)
  have hL' := cross_lt hBu hW hx hL
  have hU' : 1 * sA a (k - 1) < (M + 1) * sB b (k - 1) :=
    cross_gt hBu hW hx (by rw [Nat.one_mul]; exact hU)
  rw [Nat.one_mul] at hU'
  have hO' : M % 2 = 1 → M * sB b (k - 1) ≤ sA a (k - 1) := by
    intro hodd
    refine Nat.le_of_not_lt fun hlt => ?_
    have := cross_gt hW hBu hx' (c := M) (d := 1) (by rw [Nat.one_mul]; exact hlt)
    have := hO hodd
    omega
  rw [binary64Bits_of_trunc ha hb k M hk hM1 hM2 hL' hU' hO']
  congr 2
  apply decide_eq_decide.2
  apply and_congr_right
  intro _
  constructor
  · intro h
    have := cross_eq hBu hx' (c := M) (d := 1) (by rw [Nat.one_mul, h])
    rw [Nat.one_mul] at this; exact this.symm
  · intro h
    have := cross_eq hW hx (c := M) (d := 1) (by rw [Nat.one_mul, h])
    rw [Nat.one_mul] at this; exact this.symm

/-! ## The tail of the kernel's computation, as functions of the product -/

/-- How a result of the general routine relates to the correctly rounded bits. -/
def ElRel : ElResult → Option Nat → Prop
  | .value bits, o => o = some bits
  | .zero, o => o = some 0
  | .infinite, o => o = none
  | .fallback, _ => True

/-- The last block of `elGeneral`: tie adjustment, rounding, carry, overflow. -/
def valTail (e : Int) (M : Nat) (tie : Prop) [Decidable tie] : ElResult :=
  let m54 := if tie ∧ M % 4 = 1 then M - 1 else M
  let m := (m54 + m54 % 2) / 2
  let e := if m = 2 ^ 53 then e + 1 else e
  let m := if m = 2 ^ 53 then 2 ^ 52 else m
  if 2046 < e then .infinite
  else .value (m % 2 ^ 52 + e.toNat * 2 ^ 52)

/-- `elGeneral` after the products (`hi`, `lo` refined or not; `upper`, `M = m54`, `e`). -/
def elTail2 (q : Int) (hi lo upper M : Nat) (e : Int) (refine : Prop) [Decidable refine] :
    ElResult :=
  if refine ∧ hi % 512 = 511 ∧ 2 ^ 64 - 2 ≤ lo then .fallback
  else if e ≤ 0 then (if e < -54 then .zero else .fallback)
  else if lo ≤ 1 ∧ M % 2 = 1 ∧ M * 2 ^ (upper + 9) = hi ∧ q < 0 then .fallback
  else valTail e M (lo ≤ 1 ∧ M % 2 = 1 ∧ M * 2 ^ (upper + 9) = hi ∧ q ≤ 23 ∧ lo = 0)

theorem roundM_eq (M : Nat) (tie : Prop) [Decidable tie] :
    ((if tie ∧ M % 4 = 1 then M - 1 else M) + (if tie ∧ M % 4 = 1 then M - 1 else M) % 2) / 2 =
      roundM M (decide tie) := by
  unfold roundM
  by_cases h : tie ∧ M % 4 = 1
  · rw [if_pos h, if_pos (by simp [h.1, h.2])]; omega
  · rw [if_neg h, if_neg (by simpa using h)]

theorem roundM_range (M : Nat) (t : Bool) (h1 : 2 ^ 53 ≤ M) (h2 : M < 2 ^ 54) :
    2 ^ 52 ≤ roundM M t ∧ roundM M t ≤ 2 ^ 53 := by
  unfold roundM; split <;> omega

theorem valTail_rel (e : Int) (M : Nat) (tie : Prop) [Decidable tie] (he : 1 ≤ e)
    (hM1 : 2 ^ 53 ≤ M) (hM2 : M < 2 ^ 54) :
    ElRel (valTail e M tie) (b64pack (e - 1075) (roundM M (decide tie))) := by
  have hr := roundM_eq M tie
  have hb := roundM_range M (decide tie) hM1 hM2
  simp only [valTail]
  rw [hr]
  generalize roundM M (decide tie) = m at *
  unfold b64pack
  by_cases hm : m = 2 ^ 53
  · subst hm
    simp only [if_true]
    split <;> split <;> simp_all [ElRel] <;> omega
  · simp only [if_neg hm]
    split <;> split <;> simp_all [ElRel] <;> omega

theorem tiny_of (a b : Nat) (u : Int) (hu : u ≤ -1131) (h : sA a u < 2 ^ 54 * sB b u) :
    2 * (a * 2 ^ 1074) < b := by
  unfold sA sB at h
  rw [show u.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at h
  have h1 : a * 2 ^ 1131 ≤ a * 2 ^ (-u).toNat :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega))
  have e : 2 * (a * 2 ^ 1074) * 2 ^ 56 = a * 2 ^ 1131 := by
    rw [show 1131 = 1 + 1074 + 56 from rfl, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ 56)
  omega

/-- **The general routine's tail is right**, given the window facts about the product. -/
theorem elTail2_rel {a b : Nat} (ha : 0 < a) (hb : 0 < b) (q : Int) (hi lo upper M : Nat)
    (e : Int) (refine : Prop) [Decidable refine] (Z Y : Nat) (hY : 0 < Y)
    (hup : upper = hi / 2 ^ 63) (hM : M = hi / 2 ^ (upper + 9))
    (hlo : lo < 2 ^ 64) (hhi1 : 2 ^ 62 ≤ hi) (hhi2 : hi < 2 ^ 64)
    (h1 : (hi * 2 ^ 64 + lo) * Y < Z + Y)
    (h2 : Z < (hi * 2 ^ 64 + lo + 2 ^ 64) * Y)
    (h3 : refine → Z < (hi * 2 ^ 64 + lo + 2) * Y)
    (h4 : ¬ refine → hi % 512 ≠ 511)
    (hge : 0 ≤ q → (hi * 2 ^ 64 + lo) * Y ≤ Z)
    (hex : 0 ≤ q → q ≤ 23 → Z = (hi * 2 ^ 64 + lo) * Y)
    (hndiv : 23 < q → ∀ M c : Nat, 0 < M → M < 2 ^ 54 → Z ≠ M * (Y * 2 ^ c))
    (hbr : sA a (e - 1076) * (Y * 2 ^ (73 + upper)) = sB b (e - 1076) * Z) :
    ElRel (elTail2 q hi lo upper M e refine) (binary64Bits a b) := by
  unfold elTail2
  split
  · exact trivial
  rename_i hnf
  have hc : hi % 512 ≠ 511 ∨ Z < (hi * 2 ^ 64 + 2 ^ 64) * Y := by
    by_cases hr : refine
    · by_cases h5 : hi % 512 = 511
      · right
        have hl : lo + 2 ≤ 2 ^ 64 := by
          have : ¬ (2 ^ 64 - 2 ≤ lo) := fun h => hnf ⟨hr, h5, h⟩
          omega
        exact Nat.lt_of_lt_of_le (h3 hr) (Nat.mul_le_mul_right _ (by omega))
      · exact Or.inl h5
    · exact Or.inl (h4 hr)
  obtain ⟨hu1, hM1, hM2, hL, hU, hMG, hMK⟩ :=
    dec_window hi lo Z Y upper M hup hM hY hlo hhi1 hhi2 h1 h2 hc
  have hG : 2 ^ (73 + upper) = 2 ^ (upper + 9) * 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hW : 0 < Y * 2 ^ (73 + upper) := Nat.mul_pos hY (Nat.two_pow_pos _)
  have hnd : 23 < q → Z ≠ M * (Y * 2 ^ (73 + upper)) :=
    fun hq => hndiv hq M (73 + upper) (by omega) hM2
  clear hM hup hndiv
  generalize 2 ^ (73 + upper) = G at *
  generalize 2 ^ (upper + 9) = K at *
  have eW : M * (Y * G) = M * G * Y := by
    rw [Nat.mul_comm Y, Nat.mul_assoc]
  -- `M · G < P` gives `M < Z / W`
  have hMW : M * G < hi * 2 ^ 64 + lo → M * (Y * G) < Z := by
    intro h
    have := Nat.mul_le_mul_right Y (show M * G + 1 ≤ hi * 2 ^ 64 + lo from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  -- `M · G = P` exactly when the bits below `M` are zero
  have hPeq : M * G = hi * 2 ^ 64 + lo ↔ (M * K = hi ∧ lo = 0) := by
    rw [hG, ← Nat.mul_assoc]
    constructor
    · intro h
      omega
    · rintro ⟨h, h'⟩; rw [h, h', Nat.add_zero]
  -- `Z = M · W` forces `P = M · G`
  have hZeq : Z = M * (Y * G) → M * G = hi * 2 ^ 64 + lo := by
    intro hz
    refine Nat.le_antisymm hMG (Nat.le_of_not_lt fun hlt => ?_)
    have := hMW hlt
    omega
  split
  · split
    · -- rounds to zero
      rename_i he1 he2
      show binary64Bits a b = some 0
      apply binary64Bits_tiny ha hb
      apply tiny_of a b (e - 1076) (by omega)
      have hU2 : Z < 2 ^ 54 * (Y * G) := by
        have := Nat.mul_le_mul_right (Y * G) (show M + 1 ≤ 2 ^ 54 by omega)
        omega
      have := cross_gt (sB_pos hb _) hW hbr (c := 2 ^ 54) (d := 1) (by rw [Nat.one_mul]; exact hU2)
      rwa [Nat.one_mul] at this
    · exact trivial
  · rename_i he
    split
    · exact trivial
    rename_i hnq
    have hO : M % 2 = 1 → M * (Y * G) ≤ Z := by
      intro hodd
      by_cases hq0 : q < 0
      · have : M * G < hi * 2 ^ 64 + lo := by
          have hne : ¬ (M * K = hi ∧ lo = 0) :=
            fun h => hnq ⟨by omega, hodd, h.1, hq0⟩
          rw [← hPeq] at hne
          omega
        exact Nat.le_of_lt (hMW this)
      · have := hge (by omega)
        have := Nat.mul_le_mul_right Y hMG
        omega
    have htie : decide (lo ≤ 1 ∧ M % 2 = 1 ∧ M * K = hi ∧ q ≤ 23 ∧ lo = 0) =
        decide (M % 2 = 1 ∧ Z = M * (Y * G)) := by
      apply decide_eq_decide.2
      constructor
      · rintro ⟨_, hodd, hz, hq23, hl0⟩
        refine ⟨hodd, ?_⟩
        have hq0 : 0 ≤ q := by
          refine Int.not_lt.1 fun hq0 => hnq ⟨by omega, hodd, hz, hq0⟩
        rw [hex hq0 hq23, eW, (hPeq.2 ⟨hz, hl0⟩)]
      · rintro ⟨hodd, hz⟩
        have hP := hZeq hz
        obtain ⟨hz1, hz2⟩ := hPeq.1 hP
        have hq0 : 0 ≤ q := Int.not_lt.1 fun hq0 => hnq ⟨by omega, hodd, hz1, hq0⟩
        have hq23 : q ≤ 23 := Int.not_lt.1 fun hq => hnd hq hz
        exact ⟨by omega, hodd, hz1, hq23, hz2⟩
    have hval := value_of_window ha hb (e - 1075) M Z (Y * G) hW
      (by rw [show e - 1075 - 1 = e - 1076 by omega]; exact hbr) (by omega) hM1 hM2 hL hU hO
    rw [hval, ← htie]
    exact valTail_rel e M _ (by omega) hM1 hM2

end SimdJson.Proofs.Float
