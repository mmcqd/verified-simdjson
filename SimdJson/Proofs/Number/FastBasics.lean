import SimdJson.Proofs.Number.Generic

/-!
# Tools for the fast parser

* the buffer the fast parser reads is the byte function of the input extended by the padding
  (`byte_ext`);
* `digitRun` and `decVal` on a byte function are the digit runs and their values (`digitRun_eq`,
  `decVal_eq`);
* the specification's number is local: it only depends on the bytes up to the position after it
  (`specNum_local`), and consists of number characters (`specNum_chars`);
* the quotient the Clinger path computes is finite (`nearestBits_isSome`).
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-! ## The extended input -/

/-- The input followed by the padding. -/
def ext (inp : Input) (pad : List UInt8) : Input := { bytes := inp.bytes ++ pad.toArray, idx := inp.idx }

theorem ext_size (inp : Input) (pad : List UInt8) :
    (ext inp pad).bytes.size = inp.bytes.size + pad.length := by
  simp [ext]

theorem byte_ext (inp : Input) (pad : List UInt8) (i : Nat) :
    byte (ext inp pad) i = bufByte inp pad i := by
  unfold byte bufByte ext
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  by_cases h : i < inp.bytes.size
  · simp [h, byte_eq_getElem inp h]
  · simp [h, List.getD_eq_getElem?_getD]

theorem bufByte_eq_ext (inp : Input) (pad : List UInt8) :
    bufByte inp pad = byte (ext inp pad) := by
  funext i; rw [byte_ext]

theorem byte_ext_lt (inp : Input) (pad : List UInt8) {i : Nat} (h : i < inp.bytes.size) :
    byte (ext inp pad) i = byte inp i := by
  rw [byte_ext]; simp [bufByte, h]

/-! ## Digit runs on a byte function -/

theorem isDigit_zero : isDigit 0 = false := by decide

theorem digs_getElem (inp : Input) (i k : Nat) (hk : k < (digs inp i).length) :
    (digs inp i)[k] = byte inp (i + k) := by
  induction k generalizing i with
  | zero =>
    have h0 := digs_get' inp i 0 hk
    simp only [Nat.add_zero] at h0
    simp only [digs_cons inp h0.1 h0.2, List.getElem_cons_zero, Nat.add_zero]
  | succ k ih =>
    have h0 := digs_get' inp i 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hk' : k < (digs inp (i + 1)).length := by
      rw [digs_cons inp h0.1 h0.2] at hk; simpa using hk
    simp only [digs_cons inp h0.1 h0.2, List.getElem_cons_succ]
    rw [ih (i + 1) hk']; congr 1; omega

theorem digitRun_eq (J : Input) (a m : Nat) :
    digitRun (byte J) a m = min m (digs J a).length := by
  induction m generalizing a with
  | zero => simp [digitRun]
  | succ m ih =>
    simp only [digitRun]
    by_cases hd : isDigit (byte J a) = true
    · have ha : a < J.bytes.size := by
        by_cases h : a < J.bytes.size
        · exact h
        · rw [byte_ge J (by omega), isDigit_zero] at hd; cases hd
      rw [if_pos hd, ih, digs_cons J ha hd, List.length_cons]; omega
    · rw [if_neg hd, digs_nil J (by simp [hd])]; simp

theorem digs_shift (J : Input) : ∀ (k a : Nat), k ≤ (digs J a).length →
    (digs J a).length = k + (digs J (a + k)).length ∧
      digs J a = (digs J a).take k ++ digs J (a + k)
  | 0, a, _ => by simp
  | k + 1, a, hk => by
    have h0 := digs_get' J a 0 (by omega)
    simp only [Nat.add_zero] at h0
    have hc := digs_cons J h0.1 h0.2
    have hk' : k ≤ (digs J (a + 1)).length := by rw [hc] at hk; simp at hk; omega
    obtain ⟨h1, h2⟩ := digs_shift J k (a + 1) hk'
    rw [show a + (k + 1) = a + 1 + k by omega, hc]
    refine ⟨by simp [h1]; omega, ?_⟩
    simp only [List.take_succ_cons, List.cons_append]
    rw [← h2]

theorem decVal_succ (rd : Nat → UInt8) (a k : Nat) :
    decVal rd a (k + 1) = decVal rd a k * 10 + digitVal (rd (a + k)) := by
  unfold decVal
  rw [List.range_succ, List.foldl_append]; rfl

theorem decVal_eq (J : Input) (a : Nat) : ∀ k, k ≤ (digs J a).length →
    decVal (byte J) a k = decimalValue ((digs J a).take k)
  | 0, _ => by simp [decVal, decimalValue]
  | k + 1, hk => by
    rw [decVal_succ, decVal_eq J a k (by omega), List.take_succ,
      List.getElem?_eq_getElem (by omega), Option.toList_some, decimalValue_eq_dv,
      decimalValue_eq_dv, dv_append, digs_getElem J a k (by omega)]
    simp only [dv, List.foldl_cons, List.foldl_nil, digitVal]
    omega

theorem decVal_all (J : Input) (a k : Nat) (hk : k = (digs J a).length) :
    decVal (byte J) a k = decimalValue (digs J a) := by
  rw [decVal_eq J a k (by omega), hk, List.take_length]

/-! ## Number characters -/

theorem isNumberChar_dash : isNumberChar 0x2d = true := by decide
theorem isNumberChar_dot : isNumberChar 0x2e = true := by decide

theorem isNumberChar_of_exp {b : UInt8} (h : isExpChar b = true) : isNumberChar b = true := by
  simp only [isExpChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

theorem isNumberChar_of_sign {b : UInt8} (h : isSignChar b = true) : isNumberChar b = true := by
  simp only [isSignChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

set_option maxRecDepth 100000 in
theorem isScalarByte_of_numberChar (b : UInt8) (h : isNumberChar b = true) :
    isScalarByte b = true := by
  have key : ∀ n : Fin 256, isNumberChar (UInt8.ofNat n) = true →
      isScalarByte (UInt8.ofNat n) = true := by decide
  have := key ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  exact this h

set_option maxRecDepth 100000 in
theorem not_terminator_of_numberChar (b : UInt8) (h : isNumberChar b = true) :
    isTerminator b = false := by
  have key : ∀ n : Fin 256, isNumberChar (UInt8.ofNat n) = true →
      isTerminator (UInt8.ofNat n) = false := by decide
  have := key ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  exact this h

/-- Every byte of a digit run is a number character. -/
theorem digs_chars (J : Input) (a k : Nat) (h1 : a ≤ k) (h2 : k < a + (digs J a).length) :
    isNumberChar (byte J k) = true := by
  have := (digs_get' J a (k - a) (by omega)).2
  rw [show a + (k - a) = k by omega] at this
  exact isNumberChar_of_isDigit this

theorem specFrac_chars (J : Input) {i j : Nat} {F : List UInt8} (h : specFrac J i = some (F, j)) :
    i ≤ j ∧ ∀ k, i ≤ k → k < j → isNumberChar (byte J k) = true := by
  unfold specFrac at h
  split at h
  · rename_i hd
    split at h
    · cases h
    · cases h
      refine ⟨by omega, fun k h1 h2 => ?_⟩
      by_cases hk : k = i
      · subst hk; simp at hd; rw [hd]; decide
      · exact digs_chars J (i + 1) k (by omega) (by omega)
  · cases h; exact ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩

theorem specExp_chars (J : Input) {i j : Nat} {x : Int} (h : specExp J i = some (x, j)) :
    i ≤ j ∧ ∀ k, i ≤ k → k < j → isNumberChar (byte J k) = true := by
  unfold specExp at h
  by_cases hx : isExpChar (byte J i) = true
  · simp only [hx, ite_true] at h
    by_cases hs : isSignChar (byte J (i + 1)) = true
    · simp only [hs, ite_true] at h
      by_cases he : (digs J (i + 2)).isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        refine ⟨by omega, fun k h1 h2 => ?_⟩
        by_cases hk : k = i
        · subst hk; exact isNumberChar_of_exp hx
        · by_cases hk1 : k = i + 1
          · subst hk1; exact isNumberChar_of_sign hs
          · exact digs_chars J (i + 2) k (by omega) (by omega)
    · simp only [hs, Bool.false_eq_true, ite_false] at h
      by_cases he : (digs J (i + 1)).isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        refine ⟨by omega, fun k h1 h2 => ?_⟩
        by_cases hk : k = i
        · subst hk; exact isNumberChar_of_exp hx
        · exact digs_chars J (i + 1) k (by omega) (by omega)
  · simp only [hx] at h; simp at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩

/-- The specification's number consists of number characters and is not empty. -/
theorem specNum_chars (J : Input) (p : Nat) {nm : JsonNumber} {q : Nat}
    (h : specNum J p = some (nm, q)) :
    p < q ∧ ∀ k, p ≤ k → k < q → isNumberChar (byte J k) = true := by
  generalize hD : (if (byte J p == 0x2d) = true then p + 1 else p) = d0
  rw [specNum_unfold J p d0 hD] at h
  cases hI : digs J d0 with
  | nil => rw [hI] at h; cases h
  | cons first more =>
    rw [hI] at h
    simp only at h
    split at h
    · cases h
    · rw [← hI] at h
      split at h
      · cases h
      · rename_i F i2 hF
        split at h
        · cases h
        · rename_i x i3 hE
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hl : 0 < (digs J d0).length := by rw [hI]; simp
          obtain ⟨hF1, hF2⟩ := specFrac_chars J hF
          obtain ⟨hE1, hE2⟩ := specExp_chars J hE
          have hpd : p ≤ d0 ∧ d0 ≤ p + 1 := by rw [← hD]; split <;> omega
          refine ⟨by omega, fun k h1 h2 => ?_⟩
          by_cases hk : k < d0
          · have hk' : k = p := by omega
            have hd1 : d0 = p + 1 := by omega
            subst hk'
            by_cases hm : (byte J k == 0x2d) = true
            · simp at hm; rw [hm]; decide
            · rw [if_neg hm] at hD; omega
          · by_cases hk2 : k < d0 + (digs J d0).length
            · exact digs_chars J d0 k (by omega) hk2
            · by_cases hk3 : k < i2
              · exact hF2 k (by omega) hk3
              · exact hE2 k (by omega) h2

/-! ## Locality -/

theorem digs_local (A B : Input) (q : Nat) (hqA : q < A.bytes.size) (hqB : q < B.bytes.size)
    (hag : ∀ k, k ≤ q → byte A k = byte B k) :
    ∀ (n i : Nat), A.bytes.size - i ≤ n → i + (digs A i).length ≤ q → digs B i = digs A i
  | 0, i, h, _ => by omega
  | n + 1, i, h, hend => by
    by_cases hc : i < A.bytes.size ∧ isDigit (byte A i) = true
    · have hl := digs_cons A hc.1 hc.2
      have hiq : i < q := by rw [hl] at hend; simp at hend; omega
      have hb := hag i (by omega)
      have hcB : i < B.bytes.size ∧ isDigit (byte B i) = true := ⟨by omega, by rw [← hb]; exact hc.2⟩
      rw [digs_cons B hcB.1 hcB.2, hl, ← hb,
        digs_local A B q hqA hqB hag n (i + 1) (by omega) (by rw [hl] at hend; simp at hend; omega)]
    · rw [digs_nil A hc]
      rw [digs_nil A hc] at hend
      simp at hend
      have hb := hag i hend
      apply digs_nil B
      intro ⟨h1, h2⟩
      apply hc
      exact ⟨by omega, by rw [hb]; exact h2⟩

theorem digs_local' (A B : Input) (q i : Nat) (hqA : q < A.bytes.size) (hqB : q < B.bytes.size)
    (hag : ∀ k, k ≤ q → byte A k = byte B k) (hend : i + (digs A i).length ≤ q) :
    digs B i = digs A i :=
  digs_local A B q hqA hqB hag _ i (Nat.le_refl _) hend

theorem specFrac_local (A B : Input) (q i : Nat) (hqA : q < A.bytes.size) (hqB : q < B.bytes.size)
    (hag : ∀ k, k ≤ q → byte A k = byte B k) {F : List UInt8} {j : Nat}
    (h : specFrac A i = some (F, j)) (hj : j ≤ q) : specFrac B i = some (F, j) := by
  have hij := (specFrac_chars A h).1
  unfold specFrac at h ⊢
  rw [← hag i (by omega)]
  split at h
  · rename_i hd
    rw [if_pos hd]
    split at h
    · cases h
    · rename_i he
      have hdl := digs_local' A B q (i + 1) hqA hqB hag (by
        simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)
      rw [hdl, if_neg he]; exact h
  · rename_i hd; rw [if_neg hd]; exact h

theorem specExp_local (A B : Input) (q i : Nat) (hqA : q < A.bytes.size) (hqB : q < B.bytes.size)
    (hag : ∀ k, k ≤ q → byte A k = byte B k) {x : Int} {j : Nat}
    (h : specExp A i = some (x, j)) (hj : j ≤ q) : specExp B i = some (x, j) := by
  have hij := (specExp_chars A h).1
  unfold specExp at h ⊢
  rw [← hag i (by omega)]
  by_cases hx : isExpChar (byte A i) = true
  · simp only [hx, ite_true] at h ⊢
    generalize hes : (if isSignChar (byte A (i + 1)) = true then i + 2 else i + 1) = es at h
    by_cases he : (digs A es).isEmpty = true
    · simp [he] at h
    · simp only [he, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h
      have hne : 0 < (digs A es).length := by
        cases hd : digs A es with
        | nil => rw [hd] at he; simp at he
        | cons _ _ => simp
      have hes1 : i + 1 ≤ es := by rw [← hes]; split <;> omega
      rw [← hag (i + 1) (by omega), hes]
      have hdl := digs_local' A B q es hqA hqB hag (by omega)
      rw [hdl, if_neg he, ← h.1, ← h.2]
  · simp only [hx] at h ⊢; exact h

theorem specNum_local (A B : Input) (p q : Nat) (hqA : q < A.bytes.size) (hqB : q < B.bytes.size)
    (hag : ∀ k, k ≤ q → byte A k = byte B k) {nm : JsonNumber}
    (h : specNum A p = some (nm, q)) : specNum B p = some (nm, q) := by
  have hpq := (specNum_chars A p h).1
  have hbp := hag p (by omega)
  generalize hD : (if (byte A p == 0x2d) = true then p + 1 else p) = d0
  have hDB : (if (byte B p == 0x2d) = true then p + 1 else p) = d0 := by rw [← hbp]; exact hD
  rw [specNum_unfold A p d0 hD] at h
  rw [specNum_unfold B p d0 hDB, ← hbp]
  split at h
  · cases h
  · rename_i first more hI
    split at h
    · cases h
    · rename_i hLZ
      split at h
      · cases h
      · rename_i F i2 hF
        split at h
        · cases h
        · rename_i x i3 hE
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hFc := specFrac_chars A hF
          have hEc := specExp_chars A hE
          have hdl := digs_local' A B i3 d0 hqA hqB hag (by omega)
          rw [hdl, hI]
          simp only
          rw [if_neg hLZ, ← hI, specFrac_local A B i3 _ hqA hqB hag hF (by omega)]
          simp only
          rw [specExp_local A B i3 i2 hqA hqB hag hE (Nat.le_refl _)]
          simp only
          rw [hag i2 (by omega)]

end SimdJson.Proofs.Number
