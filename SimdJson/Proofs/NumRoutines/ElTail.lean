import SimdJson.Proofs.NumRoutines.ElArith

/-!
# `.Leisel_lemire_fast`: the whole computation equals `elGeneral`

`elMainR` is what the code computes from the normalized significand on (by `ElExec*.lean`);
`elMain_eq` says it is `elGeneral`.
-/

namespace SimdJson.Stage2

open SimdJson.Model.Stage2 (clz64 elGeneral ElResult)
open SimdJson.Format.Stage2Tables (powerOfFive128)

/-- `.Lel_round` … `.Lel_pack` as an outcome. -/
def roundRes (r : Option (BitVec 64)) : ElResult :=
  match r with
  | none => .infinite
  | some w => .value w.toNat

/-- From `.Lel_have_prod` on (`x11 = hi`, `x15 = lo`, `x12 = e0`, `d0 = q`). -/
def elTailR (hi lo e0 q : BitVec 64) : ElResult :=
  if e0.sle (hi >>> 63 ^^^ 1#64) = true then
    (if (e0 - (hi >>> 63 ^^^ 1#64)).slt (-54#64) = true then .zero else .fallback)
  else if lo.ule 1#64 = true then
    match elTie (hi >>> ((hi >>> 63 + 9#64).toNat % 64)) hi lo q with
    | none => .fallback
    | some m => roundRes (elRound m (e0 - (hi >>> 63 ^^^ 1#64)))
  else roundRes (elRound (hi >>> ((hi >>> 63 + 9#64).toNat % 64)) (e0 - (hi >>> 63 ^^^ 1#64)))

/-- The whole routine after the range checks, on the register values. -/
def elMainR (sig e thi tlo : BitVec 64) : ElResult :=
  match elProd2 (normBV sig) (normBV sig * thi) (umulh64 (normBV sig) thi) tlo with
  | none => .fallback
  | some (hi, lo) => elTailR hi lo ((e * 217706#64).sshiftRight 16 + 1087#64 - sig.clz) e

/-- The rounding and packing of `elGeneral`. -/
def natRound (m54 : Nat) (e : Int) : ElResult :=
  let m := (m54 + m54 % 2) / 2
  let e := if m = 2 ^ 53 then e + 1 else e
  let m := if m = 2 ^ 53 then 2 ^ 52 else m
  if 2046 < e then .infinite else .value (m % 2 ^ 52 + e.toNat * 2 ^ 52)

/-- The part of `elGeneral` after the products (copied). -/
def natTail (hi lo : Nat) (e0 q : Int) : ElResult :=
  let upper : Nat := hi / 2 ^ 63
  let m54 : Nat := hi / 2 ^ (upper + 9)
  let e : Int := e0 - (1 - (upper : Int))
  if e ≤ 0 then (if e < -54 then .zero else .fallback)
  else
    let lowZero := m54 * 2 ^ (upper + 9) = hi
    if lo ≤ 1 ∧ m54 % 2 = 1 ∧ lowZero ∧ q < 0 then .fallback
    else
      let tie := lo ≤ 1 ∧ m54 % 2 = 1 ∧ lowZero ∧ q ≤ 23 ∧ lo = 0
      let m54 := if tie ∧ m54 % 4 = 1 then m54 - 1 else m54
      let m := (m54 + m54 % 2) / 2
      let e := if m = 2 ^ 53 then e + 1 else e
      let m := if m = 2 ^ 53 then 2 ^ 52 else m
      if 2046 < e then .infinite
      else .value (m % 2 ^ 52 + e.toNat * 2 ^ 52)

theorem natTail_eq (hi lo : Nat) (e0 q : Int) :
    natTail hi lo e0 q =
      if e0 - (1 - ((hi / 2 ^ 63 : Nat) : Int)) ≤ 0 then
        (if e0 - (1 - ((hi / 2 ^ 63 : Nat) : Int)) < -54 then .zero else .fallback)
      else if lo ≤ 1 ∧ hi / 2 ^ (hi / 2 ^ 63 + 9) % 2 = 1 ∧
          hi / 2 ^ (hi / 2 ^ 63 + 9) * 2 ^ (hi / 2 ^ 63 + 9) = hi ∧ q < 0 then .fallback
      else natRound
        (if (lo ≤ 1 ∧ hi / 2 ^ (hi / 2 ^ 63 + 9) % 2 = 1 ∧
            hi / 2 ^ (hi / 2 ^ 63 + 9) * 2 ^ (hi / 2 ^ 63 + 9) = hi ∧ q ≤ 23 ∧ lo = 0) ∧
            hi / 2 ^ (hi / 2 ^ 63 + 9) % 4 = 1
          then hi / 2 ^ (hi / 2 ^ 63 + 9) - 1 else hi / 2 ^ (hi / 2 ^ 63 + 9))
        (e0 - (1 - ((hi / 2 ^ 63 : Nat) : Int))) := rfl

theorem roundRes_of (r : Option (BitVec 64)) (c : Prop) [Decidable c] (v : Nat)
    (h : r.map BitVec.toNat = if c then none else some v) :
    roundRes r = if c then .infinite else .value v := by
  by_cases hc : c
  · rw [if_pos hc] at h ⊢
    cases r with
    | none => rfl
    | some w => simp at h
  · rw [if_neg hc] at h ⊢
    cases r with
    | none => simp at h
    | some w => simp only [Option.map_some, Option.some.injEq] at h; simp only [roundRes, h]

theorem roundRes_eq (m e : BitVec 64) (hm : m.toNat < 2 ^ 54) (he1 : 1 ≤ e.toInt)
    (he2 : e.toInt ≤ 4000) : roundRes (elRound m e) = natRound m.toNat e.toInt := by
  rw [roundRes_of _ _ _ (elRound_eq m e hm he1 he2)]
  rfl

theorem tie_round (mo : Option (BitVec 64)) (e : BitVec 64) (he1 : 1 ≤ e.toInt)
    (he2 : e.toInt ≤ 4000) (hb : ∀ n, mo.map BitVec.toNat = some n → n < 2 ^ 54) :
    (match mo with
      | none => ElResult.fallback
      | some m => roundRes (elRound m e)) =
    (match mo.map BitVec.toNat with
      | none => ElResult.fallback
      | some n => natRound n e.toInt) := by
  cases mo with
  | none => rfl
  | some m =>
    simp only [Option.map_some]
    exact roundRes_eq m e (hb _ rfl) he1 he2

theorem elTailR_eq_core (hi lo e0 q : BitVec 64) (up : Nat) (hup1 : up ≤ 1)
    (hup : hi.toNat / 2 ^ 63 = up)
    (hx : hi >>> 63 ^^^ 1#64 = BitVec.ofNat 64 (1 - up))
    (hk : (hi >>> 63 + 9#64).toNat % 64 = up + 9)
    (he0a : -400 ≤ e0.toInt) (he0b : e0.toInt ≤ 2500) :
    elTailR hi lo e0 q = natTail hi.toNat lo.toNat e0.toInt q.toInt := by
  rw [natTail_eq, hup]
  unfold elTailR
  rw [hx, hk]
  have hhi := hi.isLt
  have hm54 : (hi >>> (up + 9)).toNat = hi.toNat / 2 ^ (up + 9) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm54lt : hi.toNat / 2 ^ (up + 9) < 2 ^ 54 := by
    rcases (by omega : up = 0 ∨ up = 1) with h | h <;> subst h <;> simp <;> omega
  have hmk : hi.toNat / 2 ^ (up + 9) * 2 ^ (up + 9) ≤ hi.toNat := Nat.div_mul_le_self _ _
  have hu : (BitVec.ofNat 64 (1 - up)).toInt = 1 - (up : Int) := by
    rcases (by omega : up = 0 ∨ up = 1) with h | h <;> subst h <;> rfl
  have hsub : (e0 - BitVec.ofNat 64 (1 - up)).toInt = e0.toInt - (1 - (up : Int)) := by
    rw [BitVec.toInt_sub, hu]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsle : e0.sle (BitVec.ofNat 64 (1 - up)) = decide (e0.toInt - (1 - (up : Int)) ≤ 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.sle_iff_toInt_le, hu]; omega
  have h54 : (e0 - BitVec.ofNat 64 (1 - up)).slt (-54#64) =
      decide (e0.toInt - (1 - (up : Int)) < -54) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, hsub]
    rw [show (-54#64 : BitVec 64).toInt = -54 from rfl]
  have hule : lo.ule 1#64 = decide (lo.toNat ≤ 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.ule_iff_toNat_le]; rfl
  rw [hsle, h54, hule]
  by_cases hE : e0.toInt - (1 - (up : Int)) ≤ 0
  · rw [if_pos (by simpa using hE), if_pos hE]
    by_cases h5 : e0.toInt - (1 - (up : Int)) < -54
    · rw [if_pos (by simpa using h5), if_pos h5]
    · rw [if_neg (by simpa using h5), if_neg h5]
  rw [if_neg (by simpa using hE), if_neg hE]
  have he1 : 1 ≤ (e0 - BitVec.ofNat 64 (1 - up)).toInt := by rw [hsub]; omega
  have he2 : (e0 - BitVec.ofNat 64 (1 - up)).toInt ≤ 4000 := by rw [hsub]; omega
  by_cases hL : lo.toNat ≤ 1
  · rw [if_pos (by simpa using hL)]
    have ht := elTie_eq (hi >>> (up + 9)) hi lo q (up + 9) (by omega) hk (by rw [hm54]; exact hmk)
    rw [hm54] at ht
    rw [tie_round _ _ he1 he2 ?hb, ht, hsub]
    case hb =>
      intro n hn
      rw [ht] at hn
      split at hn
      · split at hn
        · simp at hn
        · split at hn
          · simp at hn; omega
          · split at hn
            · simp at hn; omega
            · split at hn <;> simp at hn <;> omega
      · simp at hn; omega
    generalize hi.toNat / 2 ^ (up + 9) = m at *
    by_cases hA : m % 2 = 1
    · by_cases hB : m * 2 ^ (up + 9) = hi.toNat
      · by_cases hq : q.toInt < 0
        · simp [hL, hA, hB, hq]
        · by_cases h23 : 23 < q.toInt
          · simp [hL, hA, hB, hq, h23, show ¬ q.toInt ≤ 23 by omega]
          · by_cases h0 : lo.toNat = 0
            · by_cases h4 : m % 4 = 1
              · simp [hL, hA, hB, hq, h23, h0, h4, show q.toInt ≤ 23 by omega]
              · simp [hL, hA, hB, hq, h23, h0, h4, show q.toInt ≤ 23 by omega]
            · simp [hL, hA, hB, hq, h23, h0]
      · simp [hL, hA, hB]
    · simp [hL, hA]
  · rw [if_neg (by simpa using hL), roundRes_eq _ _ (by rw [hm54]; exact hm54lt) he1 he2, hm54, hsub,
      if_neg (fun h => hL h.1), if_neg (fun h => hL h.1.1)]

theorem elTailR_eq (hi lo e0 q : BitVec 64) (he0a : -400 ≤ e0.toInt) (he0b : e0.toInt ≤ 2500) :
    elTailR hi lo e0 q = natTail hi.toNat lo.toNat e0.toInt q.toInt := by
  have hhi := hi.isLt
  by_cases h : hi.toNat < 2 ^ 63
  · have h0 : hi >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
    exact elTailR_eq_core hi lo e0 q 0 (by omega) (by omega) (by rw [h0]; rfl) (by rw [h0]; rfl)
      he0a he0b
  · have h1 : hi >>> 63 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
    exact elTailR_eq_core hi lo e0 q 1 (by omega) (by omega) (by rw [h1]; rfl) (by rw [h1]; rfl)
      he0a he0b

/-- **The registers compute `elGeneral`** (in the table's range, for a non-zero significand). -/
theorem elMain_eq (sig : Nat) (q : Int) (h0 : 0 < sig) (h : sig < 2 ^ 64) (h1 : -342 ≤ q)
    (h2 : q ≤ 308) :
    elMainR (BitVec.ofNat 64 sig) (BitVec.ofInt 64 q)
      (BitVec.ofNat 64 (powerOfFive128 q / 2 ^ 64)) (BitVec.ofNat 64 (powerOfFive128 q % 2 ^ 64)) =
      elGeneral sig q := by
  obtain ⟨hI, -, hIlt⟩ := norm_toNat sig h0 h
  have hT := SimdJson.Proofs.Float.table_range h1 h2
  have hthi : (BitVec.ofNat 64 (powerOfFive128 q / 2 ^ 64)).toNat = powerOfFive128 q / 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have htlo : (BitVec.ofNat 64 (powerOfFive128 q % 2 ^ 64)).toNat = powerOfFive128 q % 2 ^ 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have hp := elProd2_eq (normBV (BitVec.ofNat 64 sig)) (BitVec.ofNat 64 (powerOfFive128 q / 2 ^ 64))
    (BitVec.ofNat 64 (powerOfFive128 q % 2 ^ 64))
  dsimp only at hp
  rw [hI, hthi, htlo] at hp
  have he0 := e0_toInt sig q h0 h h1 h2
  have hF := fdiv_bounds q h1 h2
  have hlz := clz64_le sig
  have hq : (BitVec.ofInt 64 q).toInt = q := toInt_ofInt_small q (by omega) (by omega)
  rw [elGeneral, if_neg (show ¬ q < -342 by omega), if_neg (show ¬ 308 < q by omega)]
  unfold elMainR
  rw [hp]
  dsimp only
  have hthi' : powerOfFive128 q / 2 ^ 64 < 2 ^ 64 := by omega
  have htlo' : powerOfFive128 q % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  generalize sig * 2 ^ clz64 sig = i at *
  generalize powerOfFive128 q / 2 ^ 64 = thi at *
  generalize powerOfFive128 q % 2 ^ 64 = tlo at *
  have hhi1 := umulh_le i thi (by omega) hthi'
  have hsec : i * tlo / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have := Nat.mul_lt_mul_of_lt_of_le hIlt (Nat.le_of_lt htlo') (by omega)
    simpa [← Nat.pow_add] using this)
  have hlo1 : i * thi % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  generalize i * thi / 2 ^ 64 = hi1 at *
  generalize i * thi % 2 ^ 64 = lo1 at *
  generalize i * tlo / 2 ^ 64 = sec at *
  have he0a : -400 ≤ ((BitVec.ofInt 64 q * 217706#64).sshiftRight 16 + 1087#64 -
      (BitVec.ofNat 64 sig).clz).toInt := by rw [he0]; omega
  have he0b : ((BitVec.ofInt 64 q * 217706#64).sshiftRight 16 + 1087#64 -
      (BitVec.ofNat 64 sig).clz).toInt ≤ 2500 := by rw [he0]; omega
  by_cases hr : hi1 % 512 = 511
  · simp only [hr, if_true, true_and]
    by_cases hc : (hi1 + (lo1 + sec) / 2 ^ 64) % 512 = 511 ∧ 2 ^ 64 - 2 ≤ (lo1 + sec) % 2 ^ 64
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      dsimp only
      rw [elTailR_eq _ _ _ _ he0a he0b, he0, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : hi1 + (lo1 + sec) / 2 ^ 64 < 2 ^ 64),
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide) : (lo1 + sec) % 2 ^ 64 < 2 ^ 64)]
      rfl
  · simp only [hr, if_false, false_and]
    rw [elTailR_eq _ _ _ _ he0a he0b, he0, hq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : hi1 < 2 ^ 64), Nat.mod_eq_of_lt hlo1]
    rfl

end SimdJson.Stage2
