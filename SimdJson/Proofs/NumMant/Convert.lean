import SimdJson.Proofs.NumMant.Ctz

/-!
# Number mantissa: the conversion kernels compute `decVal`
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 tbl16 add16)

/-- `v18`: bytes `0 … 15`. -/
abbrev C18 : BitVec 128 := 0x0f0e0d0c0b0a09080706050403020100#128

theorem digit_lane (b : UInt8) (h : isDigit b = true) :
    (b.toNat + 208) % 256 = digitVal b ∧ digitVal b ≤ 9 := by
  have := (isDigit_iff b).mp h
  have hb := b.toNat_lt
  simp only [BitVec.toNat_sub, UInt8.toNat_toBitVec, BitVec.toNat_ofNat] at this
  simp only [digitVal, show (0x30 : Nat) = 48 from rfl]
  omega

theorem foldl_congr_mem (f g : Nat → Nat → Nat) (l : List Nat) (a : Nat)
    (h : ∀ i ∈ l, ∀ acc, f acc i = g acc i) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih _ (fun i hi acc => h i (by simp [hi]) acc)

/-- The value of 16 lanes with `16 - n` leading zeros and then `n` digits. -/
theorem dec16_shift (rd : Nat → UInt8) (d n : Nat) (hn : n ≤ 16) (g : Nat → Nat)
    (hg : ∀ i, i < 16 → g i = if 16 - n ≤ i then digitVal (rd (d + (i + n - 16))) else 0) :
    dec8 g 0 * 10 ^ 8 + dec8 g 8 = decVal rd d n := by
  rw [← foldl_dec16]
  have e : (List.range 16).foldl (fun acc i => acc * 10 + g i) 0 =
      (List.range ((16 - n) + n)).foldl (fun acc i => acc * 10 + g i) 0 := by
    rw [show 16 - n + n = 16 by omega]
  rw [e, foldl_dec_zeros g (16 - n) n (fun i hi => by rw [hg i (by omega), if_neg (by omega)])]
  unfold decVal
  apply foldl_congr_mem
  intro i hi acc
  rw [List.mem_range] at hi
  rw [hg _ (by omega), if_pos (by omega), show 16 - n + i + n - 16 = i by omega]

/-- **The short conversion kernel** (`dup`, `add v18`, one-register `tbl`, reduction,
    `fmov`, `lsr #32`, `umaddl` by `10^8`): with `n` digits at `d`, `1 ≤ n ≤ 15`, and the low
    byte of `x15` equal to `n - 16`, the result is `decVal rd d n`. -/
theorem short_conv (rd : Nat → UInt8) (d n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 15)
    (hdig : ∀ j, j < n → isDigit (rd (d + j)) = true) (x15 : BitVec 64)
    (hx15 : x15.truncate 8 = BitVec.ofNat 8 (n + 240)) :
    (lane64 (kRed (tbl16 (BitVec.ofNat 128 (digitLanes rd d)) (add16 C18 (dup16 x15)))) 0).toNat
        % 2 ^ 32 * 10 ^ 8 +
      (lane64 (kRed (tbl16 (BitVec.ofNat 128 (digitLanes rd d)) (add16 C18 (dup16 x15)))) 0).toNat
        / 2 ^ 32 = decVal rd d n := by
  generalize hT : tbl16 (BitVec.ofNat 128 (digitLanes rd d)) (add16 C18 (dup16 x15)) = T
  have hlane : ∀ i, i < 16 →
      n8 T i = if 16 - n ≤ i then digitVal (rd (d + (i + n - 16))) else 0 := by
    intro i hi
    rw [← lane8_toNat T ⟨i, hi⟩, ← hT, SimdJson.Proofs.NeonSteps.lane8_tbl16,
      SimdJson.Proofs.NeonSteps.lane8_add16, lane8_dup16, hx15]
    have hc : lane8 C18 ⟨i, hi⟩ = BitVec.ofNat 8 i := by
      have : ∀ j : Fin 16, lane8 C18 j = BitVec.ofNat 8 j.val := by decide
      exact this ⟨i, hi⟩
    rw [hc]
    have hidx : (BitVec.ofNat 8 i + BitVec.ofNat 8 (n + 240)).toNat = (i + n + 240) % 256 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    by_cases hlt : 16 - n ≤ i
    · rw [if_pos hlt]
      have h16 : (BitVec.ofNat 8 i + BitVec.ofNat 8 (n + 240)).toNat < 16 := by omega
      rw [dif_pos h16]
      simp only [hidx]
      rw [lane8_toNat, n8_ofNat_digitLanes _ _ _ (by omega)]
      simp only
      rw [show (i + n + 240) % 256 = i + n - 16 by omega]
      exact (digit_lane _ (hdig _ (by omega))).1
    · rw [if_neg hlt]
      have h16 : ¬ (BitVec.ofNat 8 i + BitVec.ofNat 8 (n + 240)).toNat < 16 := by omega
      rw [dif_neg h16]
      rfl
  have hle : ∀ i, i < 16 → n8 T i ≤ 9 := by
    intro i hi
    rw [hlane i hi]
    split
    · exact (digit_lane _ (hdig _ (by omega))).2
    · omega
  obtain ⟨h0, h1⟩ := kRed_lanes T hle
  rw [lane64_zero_toNat, h0, h1]
  have hb0 := n32_lt (kRed T) 0
  rw [h0] at hb0
  rw [show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) % 2 ^ 32 = dec8 (n8 T) 0 by omega,
    show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) / 2 ^ 32 = dec8 (n8 T) 8 by omega]
  exact dec16_shift rd d n (by omega) (n8 T) hlane

/-- `v19`: bytes `3 … 18`. -/
abbrev C19 : BitVec 128 := 0x1211100f0e0d0c0b0a09080706050403#128
/-- `v20`: bytes `2, 236, 1, 236, 0, 236, 236, 236, 0, …`. -/
abbrev C20 : BitVec 128 := 0x0000000000000000ececec00ec01ec02#128

theorem lane64_zero_eq8 (v : BitVec 128) :
    lane64 v 0 = lane8 v 7 ++ lane8 v 6 ++ lane8 v 5 ++ lane8 v 4 ++ lane8 v 3 ++ lane8 v 2 ++
      lane8 v 1 ++ lane8 v 0 := by
  simp only [lane64, lane8, Fin.val_zero, Nat.reduceMul]
  have e : ∀ j : Fin 16, j.val = j.val := fun _ => rfl
  simp only [show ((7 : Fin 16) : Nat) = 7 from rfl, show ((6 : Fin 16) : Nat) = 6 from rfl,
    show ((5 : Fin 16) : Nat) = 5 from rfl, show ((4 : Fin 16) : Nat) = 4 from rfl,
    show ((3 : Fin 16) : Nat) = 3 from rfl, show ((2 : Fin 16) : Nat) = 2 from rfl,
    show ((1 : Fin 16) : Nat) = 1 from rfl, Nat.reduceMul]
  bv_decide

/-- The table byte the two-register `tbl` selects from `{v2, v3}` holding the digit lanes at
    `d` and `d + 16`. -/
theorem tblSel_digits (rd : Nat → UInt8) (d : Nat) (R : BitVec 5 → BitVec 128)
    (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd d))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (d + 16))) (k : Nat) (hk : k < 32) :
    (tblSel R 2#5 k).toNat = ((rd (d + k)).toNat + 208) % 256 := by
  unfold tblSel
  rw [dif_pos hk, lane8_toNat]
  by_cases h16 : k < 16
  · rw [show BitVec.ofNat 5 (k / 16) = 0#5 by rw [Nat.div_eq_of_lt h16],
      show (2#5 : BitVec 5) + 0#5 = 2#5 from rfl, hR2]
    simp only
    rw [n8_ofNat_digitLanes _ _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt h16]
  · rw [show BitVec.ofNat 5 (k / 16) = 1#5 by rw [show k / 16 = 1 by omega],
      show (2#5 : BitVec 5) + 1#5 = 3#5 from rfl, hR3]
    simp only
    rw [n8_ofNat_digitLanes _ _ _ (Nat.mod_lt _ (by decide)),
      show d + 16 + k % 16 = d + k by omega]

/-- **The low 16 digits of the long integer path** (`v19`-indexed two-register `tbl` and the
    reduction): `decVal rd (d + il2) 16`. -/
theorem long_conv_lo (rd : Nat → UInt8) (d il2 : Nat) (h2 : il2 ≤ 2)
    (hdig : ∀ j, j < 16 + il2 → isDigit (rd (d + j)) = true) (x15 : BitVec 64)
    (hx15 : x15.truncate 8 = BitVec.ofNat 8 (il2 + 253)) (R : BitVec 5 → BitVec 128)
    (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd d))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (d + 16))) :
    (lane64 (kRed (tblN 16 1 R 2#5 (add16 C19 (dup16 x15)))) 0).toNat % 2 ^ 32 * 10 ^ 8 +
      (lane64 (kRed (tblN 16 1 R 2#5 (add16 C19 (dup16 x15)))) 0).toNat / 2 ^ 32 =
        decVal rd (d + il2) 16 := by
  generalize hT : tblN 16 1 R 2#5 (add16 C19 (dup16 x15)) = T
  have hlane : ∀ i, i < 16 →
      n8 T i = if 16 - 16 ≤ i then digitVal (rd (d + il2 + (i + 16 - 16))) else 0 := by
    intro i hi
    rw [if_pos (by omega), ← lane8_toNat T ⟨i, hi⟩, ← hT, lane8_tblN16,
      SimdJson.Proofs.NeonSteps.lane8_add16, lane8_dup16, hx15]
    have hc : lane8 C19 ⟨i, hi⟩ = BitVec.ofNat 8 (i + 3) := by
      have : ∀ j : Fin 16, lane8 C19 j = BitVec.ofNat 8 (j.val + 3) := by decide
      exact this ⟨i, hi⟩
    rw [hc]
    have hidx : (BitVec.ofNat 8 (i + 3) + BitVec.ofNat 8 (il2 + 253)).toNat = i + il2 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hidx, tblSel_digits rd d R hR2 hR3 _ (by omega),
      show d + il2 + (i + 16 - 16) = d + (i + il2) by omega]
    exact (digit_lane _ (hdig _ (by omega))).1
  have hle : ∀ i, i < 16 → n8 T i ≤ 9 := by
    intro i hi
    rw [hlane i hi, if_pos (by omega)]
    rw [show d + il2 + (i + 16 - 16) = d + (i + il2) by omega]
    exact (digit_lane _ (hdig _ (by omega))).2
  obtain ⟨h0, h1⟩ := kRed_lanes T hle
  rw [lane64_zero_toNat, h0, h1]
  have hb0 := n32_lt (kRed T) 0
  rw [h0] at hb0
  rw [show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) % 2 ^ 32 = dec8 (n8 T) 0 by omega,
    show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) / 2 ^ 32 = dec8 (n8 T) 8 by omega]
  exact dec16_shift rd (d + il2) 16 (by omega) (n8 T) hlane

end SimdJson.Stage2.NumMant
