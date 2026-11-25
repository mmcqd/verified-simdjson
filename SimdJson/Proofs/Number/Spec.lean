import SimdJson.Model.Stage2Number
import SimdJson.Proofs.JsonSpecFuel

/-!
# The specification's number rule, position by position

`numberAt` runs `parseNumber` on the run of number characters at `p`. Here it is restated as a
function of positions in the input (`specNum`): the digit runs (`digs`), the fraction and the
exponent, and the position after the number. `numberValue_eq` is the form the parser proofs use.
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-! ## Bytes from a position -/

/-- The input from position `i` on. -/
def bytesFrom (inp : Input) (i : Nat) : List UInt8 := inp.bytes.toList.drop i

theorem byte_eq_getElem (inp : Input) {i : Nat} (h : i < inp.bytes.size) :
    byte inp i = inp.bytes[i] := by
  simp [byte, Array.getD, h]

theorem byte_ge (inp : Input) {i : Nat} (h : inp.bytes.size ≤ i) : byte inp i = 0 := by
  simp [byte, Array.getD, Nat.not_lt.mpr h]

theorem bytesFrom_cons (inp : Input) {i : Nat} (h : i < inp.bytes.size) :
    bytesFrom inp i = byte inp i :: bytesFrom inp (i + 1) := by
  unfold bytesFrom
  rw [List.drop_eq_getElem_cons (by simpa using h), byte_eq_getElem inp h]
  simp

theorem bytesFrom_nil (inp : Input) {i : Nat} (h : inp.bytes.size ≤ i) : bytesFrom inp i = [] := by
  unfold bytesFrom
  exact List.drop_eq_nil_of_le (by simpa using h)

theorem bytesFrom_length (inp : Input) (i : Nat) :
    (bytesFrom inp i).length = inp.bytes.size - i := by
  simp [bytesFrom]

/-! ## Digit runs -/

/-- The run of digits at `i`. -/
def digs (inp : Input) (i : Nat) : List UInt8 := (takeDigits (bytesFrom inp i)).1

theorem takeDigits_cons_digit {b : UInt8} {t : List UInt8} (h : isDigit b = true) :
    takeDigits (b :: t) = (b :: (takeDigits t).1, (takeDigits t).2) := by
  simp [takeDigits, h]

theorem takeDigits_cons_nondigit {b : UInt8} {t : List UInt8} (h : isDigit b = false) :
    takeDigits (b :: t) = ([], b :: t) := by
  simp [takeDigits, h]

/-- Digits continue the run. -/
theorem digs_cons (inp : Input) {i : Nat} (h : i < inp.bytes.size) (hd : isDigit (byte inp i) = true) :
    digs inp i = byte inp i :: digs inp (i + 1) := by
  unfold digs; rw [bytesFrom_cons inp h, takeDigits_cons_digit hd]

/-- The run ends at a non-digit or the end of the input. -/
theorem digs_nil (inp : Input) {i : Nat}
    (h : ¬ (i < inp.bytes.size ∧ isDigit (byte inp i) = true)) : digs inp i = [] := by
  unfold digs
  by_cases hi : i < inp.bytes.size
  · have hd : isDigit (byte inp i) = false := by simpa [hi] using h
    rw [bytesFrom_cons inp hi, takeDigits_cons_nondigit hd]
  · rw [bytesFrom_nil inp (by omega)]; rfl

theorem digs_step (inp : Input) (i : Nat) :
    digs inp i = if i < inp.bytes.size ∧ isDigit (byte inp i) = true
      then byte inp i :: digs inp (i + 1) else [] := by
  split
  · rename_i h; exact digs_cons inp h.1 h.2
  · rename_i h; exact digs_nil inp h

theorem takeDigits_bytesFrom (inp : Input) : ∀ (n i : Nat), inp.bytes.size - i ≤ n →
    takeDigits (bytesFrom inp i) = (digs inp i, bytesFrom inp (i + (digs inp i).length))
  | 0, i, h => by
    rw [digs_nil inp (by omega)]; simp only [List.length_nil, Nat.add_zero]
    rw [bytesFrom_nil inp (by omega)]; rfl
  | n + 1, i, h => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · have ih := takeDigits_bytesFrom inp n (i + 1) (by omega)
      rw [digs_cons inp hc.1 hc.2, bytesFrom_cons inp hc.1, takeDigits_cons_digit hc.2, ih]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [digs_nil inp hc]; simp only [List.length_nil, Nat.add_zero]
      by_cases hi : i < inp.bytes.size
      · have hd : isDigit (byte inp i) = false := by simpa [hi] using hc
        rw [bytesFrom_cons inp hi, takeDigits_cons_nondigit hd]
      · rw [bytesFrom_nil inp (by omega)]; rfl

theorem digs_snd (inp : Input) (i : Nat) :
    (takeDigits (bytesFrom inp i)).2 = bytesFrom inp (i + (digs inp i).length) := by
  rw [takeDigits_bytesFrom inp _ i (Nat.le_refl _)]

/-- Every byte of the run is a digit inside the input. -/
theorem digs_get (inp : Input) : ∀ (n i : Nat), inp.bytes.size - i ≤ n →
    ∀ k, k < (digs inp i).length → i + k < inp.bytes.size ∧ isDigit (byte inp (i + k)) = true
  | 0, i, h, k, hk => by rw [digs_nil inp (by omega)] at hk; simp at hk
  | n + 1, i, h, k, hk => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · rw [digs_cons inp hc.1 hc.2] at hk
      cases k with
      | zero => simpa using hc
      | succ k =>
        have := digs_get inp n (i + 1) (by omega) k (by simpa using hk)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rw [digs_nil inp hc] at hk; simp at hk

theorem digs_get' (inp : Input) (i k : Nat) (hk : k < (digs inp i).length) :
    i + k < inp.bytes.size ∧ isDigit (byte inp (i + k)) = true :=
  digs_get inp _ i (Nat.le_refl _) k hk

/-- After the run: a non-digit, or the end of the input. -/
theorem digs_end (inp : Input) : ∀ (n i : Nat), inp.bytes.size - i ≤ n →
    ¬ (i + (digs inp i).length < inp.bytes.size ∧
      isDigit (byte inp (i + (digs inp i).length)) = true)
  | 0, i, h => by rw [digs_nil inp (by omega)]; simp; omega
  | n + 1, i, h => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · rw [digs_cons inp hc.1 hc.2]
      have := digs_end inp n (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this
    · rw [digs_nil inp hc]; simpa using hc

theorem digs_end' (inp : Input) (i : Nat) :
    ¬ (i + (digs inp i).length < inp.bytes.size ∧
      isDigit (byte inp (i + (digs inp i).length)) = true) :=
  digs_end inp _ i (Nat.le_refl _)

theorem digs_le (inp : Input) (i : Nat) (hi : i ≤ inp.bytes.size) :
    i + (digs inp i).length ≤ inp.bytes.size := by
  rcases Nat.eq_zero_or_pos (digs inp i).length with h | h
  · omega
  · have := (digs_get' inp i ((digs inp i).length - 1) (by omega)).1; omega

/-! ## Decimal values -/

/-- Decimal accumulation from `acc`. -/
def dv (acc : Nat) (D : List UInt8) : Nat := D.foldl (fun acc d => 10 * acc + (d.toNat - 0x30)) acc

theorem decimalValue_eq_dv (D : List UInt8) : decimalValue D = dv 0 D := by
  unfold decimalValue dv; rfl

theorem dv_cons (acc : Nat) (b : UInt8) (D : List UInt8) :
    dv acc (b :: D) = dv (10 * acc + (b.toNat - 0x30)) D := by
  unfold dv; rfl

theorem dv_append (acc : Nat) (A B : List UInt8) : dv acc (A ++ B) = dv (dv acc A) B := by
  simp [dv, List.foldl_append]

theorem dv_eq (acc : Nat) (D : List UInt8) : dv acc D = acc * 10 ^ D.length + dv 0 D := by
  induction D generalizing acc with
  | nil => simp [dv]
  | cons b D ih =>
    rw [dv_cons, dv_cons, ih, ih (10 * 0 + _)]
    simp only [List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.mul_zero, Nat.zero_add]
    rw [show 10 * acc * 10 ^ D.length = acc * (10 ^ D.length * 10) by
      rw [Nat.mul_comm 10 acc, Nat.mul_assoc, Nat.mul_comm 10]]
    omega

theorem dv_lt_gen (D : List UInt8) (hD : ∀ x ∈ D, isDigit x = true) :
    ∀ (acc k : Nat), acc < 10 ^ k → dv acc D < 10 ^ (k + D.length) := by
  induction D with
  | nil => intro acc k h; simpa [dv] using h
  | cons b D ih =>
    intro acc k h
    rw [dv_cons]
    have hb := hD b (by simp)
    simp [isDigit] at hb
    have hb2 : b.toNat ≤ 0x39 := hb.2
    have := ih (fun x hx => hD x (by simp [hx])) (10 * acc + (b.toNat - 0x30)) (k + 1) (by
      rw [Nat.pow_succ]; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem dv_lt (D : List UInt8) (hD : ∀ x ∈ D, isDigit x = true) : dv 0 D < 10 ^ D.length := by
  simpa using dv_lt_gen D hD 0 0 (by decide)

/-! ## The specification, by positions -/

/-- `parseFraction` at position `i`: the fraction digits and the position after them. -/
def specFrac (inp : Input) (i : Nat) : Option (List UInt8 × Nat) :=
  if byte inp i == 0x2e then
    if (digs inp (i + 1)).isEmpty then none
    else some (digs inp (i + 1), i + 1 + (digs inp (i + 1)).length)
  else some ([], i)

/-- `parseExponent` at position `i`: the exponent and the position after it. -/
def specExp (inp : Input) (i : Nat) : Option (Int × Nat) :=
  if isExpChar (byte inp i) then
    let b1 := byte inp (i + 1)
    let es := if isSignChar b1 then i + 2 else i + 1
    if (digs inp es).isEmpty then none
    else some (if b1 == 0x2d then -(decimalValue (digs inp es) : Int)
      else decimalValue (digs inp es), es + (digs inp es).length)
  else some (0, i)

/-- `parseNumber` at position `p`: the number and the position after it. -/
def specNum (inp : Input) (p : Nat) : Option (JsonNumber × Nat) :=
  let neg := byte inp p == 0x2d
  let d0 := if neg then p + 1 else p
  match digs inp d0 with
  | [] => none
  | first :: more =>
    if first == 0x30 && !more.isEmpty then none
    else
      match specFrac inp (d0 + (digs inp d0).length) with
      | none => none
      | some (F, i2) =>
        match specExp inp i2 with
        | none => none
        | some (x, i3) =>
          some ({ negative := neg, mantissa := decimalValue (digs inp d0 ++ F),
                  exponent := x - F.length,
                  integral := F.isEmpty && !isExpChar (byte inp i2) }, i3)

theorem parseFraction_bytesFrom (inp : Input) (i : Nat) :
    parseFraction (bytesFrom inp i) = (specFrac inp i).map (fun r => (r.1, bytesFrom inp r.2)) := by
  unfold specFrac
  by_cases hi : i < inp.bytes.size
  · rw [bytesFrom_cons inp hi]
    simp only [parseFraction]
    by_cases hd : (byte inp i == 0x2e) = true
    · simp only [hd, ite_true]
      rw [takeDigits_bytesFrom inp _ _ (Nat.le_refl _)]
      by_cases he : (digs inp (i + 1)).isEmpty = true
      · simp [he]
      · simp [he]
    · simp only [hd]; simp [bytesFrom_cons inp hi]
  · rw [bytesFrom_nil inp (by omega), byte_ge inp (by omega)]
    simp [parseFraction, bytesFrom_nil inp (show inp.bytes.size ≤ i by omega)]

theorem startsExponent_bytesFrom (inp : Input) (i : Nat) :
    startsExponent (bytesFrom inp i) = isExpChar (byte inp i) := by
  by_cases hi : i < inp.bytes.size
  · rw [bytesFrom_cons inp hi]; rfl
  · rw [bytesFrom_nil inp (by omega), byte_ge inp (by omega)]; rfl

theorem parseExponent_bytesFrom (inp : Input) (i : Nat) :
    parseExponent (bytesFrom inp i) = (specExp inp i).map (fun r => (r.1, bytesFrom inp r.2)) := by
  unfold specExp
  by_cases hi : i < inp.bytes.size
  · rw [bytesFrom_cons inp hi]
    simp only [parseExponent]
    by_cases hd : isExpChar (byte inp i) = true
    · have hd' : (byte inp i == 0x65 || byte inp i == 0x45) = true := hd
      simp only [hd', hd, ite_true]
      by_cases hi1 : i + 1 < inp.bytes.size
      · rw [bytesFrom_cons inp hi1]
        simp only
        by_cases hm : (byte inp (i + 1) == 0x2d) = true
        · have hs : isSignChar (byte inp (i + 1)) = true := by simp [isSignChar, hm]
          simp only [hm, hs, ite_true]
          rw [takeDigits_bytesFrom inp _ _ (Nat.le_refl _)]
          by_cases he : (digs inp (i + 2)).isEmpty = true
          · simp [he]
          · simp [he]
        · by_cases hp : (byte inp (i + 1) == 0x2b) = true
          · have hs : isSignChar (byte inp (i + 1)) = true := by simp [isSignChar, hp]
            simp only [hm, hp, hs, ite_true, Bool.false_eq_true, ite_false]
            rw [takeDigits_bytesFrom inp _ _ (Nat.le_refl _)]
            by_cases he : (digs inp (i + 2)).isEmpty = true
            · simp [he]
            · simp [he]
          · have hs : isSignChar (byte inp (i + 1)) = false := by
              simp only [isSignChar]; simp_all
            simp only [hm, hp, hs, Bool.false_eq_true, ite_false]
            rw [← bytesFrom_cons inp hi1, takeDigits_bytesFrom inp _ _ (Nat.le_refl _)]
            by_cases he : (digs inp (i + 1)).isEmpty = true
            · simp [he]
            · simp [he]
      · rw [bytesFrom_nil inp (by omega), byte_ge inp (by omega)]
        have : digs inp (i + 1) = [] := digs_nil inp (by omega)
        simp [isSignChar, this, takeDigits]
    · have hd' : (byte inp i == 0x65 || byte inp i == 0x45) = false := by
        simpa [isExpChar] using hd
      simp only [hd']; simp [hd, bytesFrom_cons inp hi]
  · rw [bytesFrom_nil inp (by omega), byte_ge inp (by omega)]
    simp [parseExponent, isExpChar, bytesFrom_nil inp (show inp.bytes.size ≤ i by omega)]

theorem parseNumber_bytesFrom (inp : Input) (p : Nat) (hp : p < inp.bytes.size) :
    parseNumber (bytesFrom inp p) = (specNum inp p).map (fun r => (r.1, bytesFrom inp r.2)) := by
  unfold parseNumber specNum
  rw [bytesFrom_cons inp hp]
  have key : ∀ (neg : Bool) (d0 : Nat),
      (match (takeDigits (bytesFrom inp d0)).1 with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits (bytesFrom inp d0)).2 with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits (bytesFrom inp d0)).1 ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) =
      Option.map (fun r => (r.1, bytesFrom inp r.2))
      (match digs inp d0 with
      | [] => none
      | first :: more =>
        if (first == 0x30 && !more.isEmpty) = true then none
        else
          match specFrac inp (d0 + (digs inp d0).length) with
          | none => none
          | some (F, i2) =>
            match specExp inp i2 with
            | none => none
            | some (x, i3) =>
              some ({ negative := neg, mantissa := decimalValue (digs inp d0 ++ F),
                      exponent := x - F.length,
                      integral := F.isEmpty && !isExpChar (byte inp i2) }, i3)) := by
    intro neg d0
    rw [takeDigits_bytesFrom inp _ _ (Nat.le_refl _)]
    simp only
    generalize digs inp d0 = D
    cases D with
    | nil => rfl
    | cons first more =>
      simp only
      split
      · rfl
      · rw [parseFraction_bytesFrom]
        cases specFrac inp (d0 + (first :: more).length) with
        | none => rfl
        | some r =>
          obtain ⟨F, i2⟩ := r
          simp only [Option.map_some]
          rw [parseExponent_bytesFrom, startsExponent_bytesFrom]
          cases specExp inp i2 with
          | none => rfl
          | some r => obtain ⟨x, i3⟩ := r; rfl
  by_cases hm : (byte inp p == 0x2d) = true
  · simp only [hm, ite_true]
    exact key true (p + 1)
  · simp only [hm, Bool.false_eq_true, ite_false]
    rw [← bytesFrom_cons inp hp]
    exact key false p

/-! ## The run of number characters -/

/-- `t` does not start with a number character. -/
def NoNumHead (t : List UInt8) : Prop := ∀ b t', t = b :: t' → isNumberChar b = false

theorem isNumberChar_of_isDigit {b : UInt8} (h : isDigit b = true) : isNumberChar b = true := by
  simp [isNumberChar, h]

theorem takeDigits_append (l t : List UInt8) (ht : NoNumHead t) :
    takeDigits (l ++ t) = ((takeDigits l).1, (takeDigits l).2 ++ t) := by
  induction l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := ht b t' rfl
      have hd : isDigit b = false := by
        cases h : isDigit b; rfl; simp [isNumberChar_of_isDigit h] at this
      simp [takeDigits, hd]
  | cons b l ih => simp only [List.cons_append, takeDigits]; split <;> simp [ih]

theorem not_numChar {b : UInt8} (h : isNumberChar b = false) :
    isDigit b = false ∧ b ≠ 0x2d ∧ b ≠ 0x2b ∧ b ≠ 0x2e ∧ b ≠ 0x65 ∧ b ≠ 0x45 := by
  simp [isNumberChar] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem noNumHead_dot {t : List UInt8} (ht : NoNumHead t) :
    ∀ b t', t = b :: t' → (b == 0x2e) = false := by
  intro b t' h; have := not_numChar (ht b t' h); simp [this.2.2.2.1]

theorem parseFraction_append (l t : List UInt8) (ht : NoNumHead t) :
    parseFraction (l ++ t) = (parseFraction l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' => simp [parseFraction, noNumHead_dot ht b t' rfl]
  | cons b l =>
    simp only [List.cons_append, parseFraction]
    split
    · rw [takeDigits_append l t ht]; split <;> simp_all
    · simp

theorem parseExponent_append (l t : List UInt8) (ht : NoNumHead t) :
    parseExponent (l ++ t) = (parseExponent l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      simp [parseExponent, this.2.2.2.2.1, this.2.2.2.2.2]
  | cons b l =>
    simp only [List.cons_append, parseExponent]
    by_cases he : (b == 101 || b == 69) = true
    · simp only [he, ite_true]
      cases l with
      | nil =>
        cases t with
        | nil => simp [takeDigits]
        | cons c t' =>
          have := not_numChar (ht c t' rfl)
          have h1 : (c == 45) = false := by simp [this.2.1]
          have h2 : (c == 43) = false := by simp [this.2.2.1]
          simp [h1, h2, takeDigits, this.1]
      | cons c l =>
        simp only [List.cons_append]
        by_cases h1 : (c == 45) = true
        · simp only [h1, ite_true, takeDigits_append l t ht]; split <;> simp
        · by_cases h2 : (c == 43) = true
          · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false, takeDigits_append l t ht]
            split <;> simp
          · simp only [h1, h2, Bool.false_eq_true, ite_false]
            rw [← List.cons_append, takeDigits_append (c :: l) t ht]; split <;> simp
    · simp [he]

theorem startsExponent_append (s t : List UInt8) (ht : NoNumHead t) :
    startsExponent (s ++ t) = startsExponent s := by
  cases s with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      simp [startsExponent, this.2.2.2.2.1, this.2.2.2.2.2]
  | cons b s => rfl

theorem parseNumber_core_append (u t : List UInt8) (ht : NoNumHead t) (neg : Bool) :
    (match (takeDigits (u ++ t)).fst with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits (u ++ t)).snd with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits (u ++ t)).fst ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) =
    Option.map (fun p => (p.fst, p.snd ++ t))
      (match (takeDigits u).fst with
      | [] => none
      | first :: more =>
        if (first == 48 && !more.isEmpty) = true then none
        else
          match parseFraction (takeDigits u).snd with
          | none => none
          | some (fracDigits, s) =>
            match parseExponent s with
            | none => none
            | some (exponent, rest) =>
              some (JsonNumber.mk neg (decimalValue ((takeDigits u).fst ++ fracDigits))
                (exponent - ↑fracDigits.length) (fracDigits.isEmpty && !startsExponent s), rest)) := by
  rw [takeDigits_append u t ht]
  simp only
  generalize takeDigits u = p
  obtain ⟨d, r⟩ := p
  cases d with
  | nil => rfl
  | cons first more =>
    simp only
    split
    · rfl
    · rw [parseFraction_append r t ht]
      cases parseFraction r with
      | none => rfl
      | some q =>
        obtain ⟨fd, s⟩ := q
        simp only [Option.map_some]
        rw [parseExponent_append s t ht, startsExponent_append s t ht]
        cases parseExponent s with
        | none => rfl
        | some e => obtain ⟨ex, rest⟩ := e; rfl

theorem parseNumber_append (l t : List UInt8) (ht : NoNumHead t) :
    parseNumber (l ++ t) = (parseNumber l).map (fun p => (p.1, p.2 ++ t)) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have := not_numChar (ht b t' rfl)
      have h1 : (b == 45) = false := by simp [this.2.1]
      simp [parseNumber, h1, takeDigits, this.1]
  | cons b l =>
    simp only [List.cons_append, parseNumber]
    by_cases h1 : (b == 45) = true
    · simp only [h1, ite_true]
      exact parseNumber_core_append l t ht true
    · simp only [h1, Bool.false_eq_true, ite_false]
      rw [← List.cons_append]
      exact parseNumber_core_append (b :: l) t ht false

theorem noNumHead_dropWhile (l : List UInt8) : NoNumHead (l.dropWhile isNumberChar) := by
  induction l with
  | nil => intro b t h; cases h
  | cons c l ih =>
    simp only [List.dropWhile_cons]
    split
    · exact ih
    · rename_i hc; intro b t h; cases h; simpa using hc

theorem numberRun_eq (inp : Input) : ∀ (fuel p : Nat), inp.bytes.size - p ≤ fuel →
    numberRun inp fuel p = (bytesFrom inp p).takeWhile isNumberChar
  | 0, p, h => by
    simp only [numberRun]; rw [bytesFrom_nil inp (by omega)]; rfl
  | fuel + 1, p, h => by
    simp only [numberRun]
    by_cases hp : p < inp.bytes.size
    · rw [bytesFrom_cons inp hp]
      by_cases hn : isNumberChar (byte inp p) = true
      · rw [List.takeWhile_cons_of_pos hn, if_pos (by simpa [hp] using hn),
          numberRun_eq inp fuel (p + 1) (by omega)]
      · rw [List.takeWhile_cons_of_neg hn, if_neg (by simpa using fun _ => hn)]
    · simp only [hp, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [bytesFrom_nil inp (by omega)]; rfl

/-! ## `numberAt` and `numberValue` by positions -/

theorem digs_le_of_ne (inp : Input) (i : Nat) (h : digs inp i ≠ []) :
    i + (digs inp i).length ≤ inp.bytes.size := by
  have hl : 0 < (digs inp i).length := List.length_pos_iff.mpr h
  have := (digs_get' inp i ((digs inp i).length - 1) (by omega)).1; omega

theorem specFrac_le (inp : Input) {i : Nat} (hi : i ≤ inp.bytes.size) {F : List UInt8} {j : Nat}
    (h : specFrac inp i = some (F, j)) : j ≤ inp.bytes.size := by
  unfold specFrac at h
  split at h
  · split at h
    · cases h
    · rename_i he; cases h
      have := digs_le_of_ne inp (i + 1) (by simpa using he); omega
  · cases h; exact hi

theorem specExp_le (inp : Input) {i : Nat} (hi : i ≤ inp.bytes.size) {x : Int} {j : Nat}
    (h : specExp inp i = some (x, j)) : j ≤ inp.bytes.size := by
  unfold specExp at h
  by_cases hx : isExpChar (byte inp i) = true
  · simp only [hx, ite_true] at h
    generalize (if isSignChar (byte inp (i + 1)) = true then i + 2 else i + 1) = es at h
    by_cases he : (digs inp es).isEmpty = true
    · simp [he] at h
    · simp only [he, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact digs_le_of_ne _ _ (by simpa using he)
  · simp only [hx] at h; simp at h; rw [← h.2]; exact hi

theorem specNum_le (inp : Input) {p : Nat} (hp : p < inp.bytes.size) {n : JsonNumber} {q : Nat}
    (h : specNum inp p = some (n, q)) : q ≤ inp.bytes.size := by
  unfold specNum at h
  simp only at h
  split at h
  · cases h
  · rename_i D first more hD
    split at h
    · cases h
    · have hd0 : (if (byte inp p == 0x2d) = true then p + 1 else p) ≤ inp.bytes.size := by
        split <;> omega
      have h1 := digs_le_of_ne inp _ (by rw [hD]; simp)
      split at h
      · cases h
      · rename_i F i2 hF
        have h2 := specFrac_le inp (by omega) hF
        split at h
        · cases h
        · rename_i x i3 hE
          cases h
          exact specExp_le inp h2 hE

/-- `numberAt` by positions. -/
theorem numberAt_eq_spec (inp : Input) (p : Nat) (hp : p < inp.bytes.size) :
    numberAt inp p = (specNum inp p).bind (fun r => (toDomNumber r.1).map (fun d => (d, r.2))) := by
  unfold numberAt
  simp only
  rw [numberRun_eq inp _ p (Nat.le_refl _)]
  have hsplit := List.takeWhile_append_dropWhile (p := isNumberChar) (l := bytesFrom inp p)
  have hlen := congrArg List.length hsplit
  rw [List.length_append, bytesFrom_length] at hlen
  have hpn := parseNumber_bytesFrom inp p hp
  rw [← hsplit, parseNumber_append _ _ (noNumHead_dropWhile _)] at hpn
  cases hs : specNum inp p with
  | none =>
    rw [hs] at hpn
    cases hr : parseNumber ((bytesFrom inp p).takeWhile isNumberChar) with
    | none => rfl
    | some r => rw [hr] at hpn; cases hpn
  | some r =>
    obtain ⟨n, q⟩ := r
    have hq := specNum_le inp hp hs
    rw [hs] at hpn
    cases hr : parseNumber ((bytesFrom inp p).takeWhile isNumberChar) with
    | none => rw [hr] at hpn; cases hpn
    | some r =>
      obtain ⟨n', rest⟩ := r
      rw [hr] at hpn
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpn
      obtain ⟨rfl, hrest⟩ := hpn
      have hlt := JsonSpecFuel.parseNumber_length hr
      have hl := congrArg List.length hrest
      rw [List.length_append, bytesFrom_length] at hl
      simp only [Option.bind_some]
      congr 1; funext d; congr 1; omega

/-- `numberValue` by positions. -/
theorem numberValue_eq_spec (inp : Input) (p : Nat) (root : Bool) (hp : p < inp.bytes.size) :
    numberValue inp p root = (specNum inp p).bind (fun r =>
      if (if root then rootTerminatedAt inp r.2 else terminatedAt inp r.2) = true
      then toDomNumber r.1 else none) := by
  unfold numberValue
  rw [numberAt_eq_spec inp p hp]
  cases specNum inp p with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    cases toDomNumber r.1 with
    | none => simp
    | some d => simp

/-- The run `parseNumber` sees succeeds whenever `specNum` does (for `hFallback`). -/
theorem parseNumber_run_of_spec (inp : Input) (p : Nat) (hp : p < inp.bytes.size)
    {n : JsonNumber} {q : Nat} (h : specNum inp p = some (n, q)) :
    ∃ rest, parseNumber (numberRun inp (inp.bytes.size - p) p) = some (n, rest) := by
  rw [numberRun_eq inp _ p (Nat.le_refl _)]
  have hsplit := List.takeWhile_append_dropWhile (p := isNumberChar) (l := bytesFrom inp p)
  have hpn := parseNumber_bytesFrom inp p hp
  rw [← hsplit, parseNumber_append _ _ (noNumHead_dropWhile _), h] at hpn
  cases hr : parseNumber ((bytesFrom inp p).takeWhile isNumberChar) with
  | none => rw [hr] at hpn; cases hpn
  | some r =>
    obtain ⟨n', rest⟩ := r
    rw [hr] at hpn
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpn
    exact ⟨rest, by rw [hpn.1]⟩

end SimdJson.Proofs.Number
