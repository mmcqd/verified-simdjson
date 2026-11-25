import SimdJson.Proofs.Number.FastBasics

/-!
# The fast parser's scan against the specification

On any input `J`, reading `byte J` (which is what the fast parser reads, with `J` the input
extended by the padding): whatever `fastScan` decides is what `specNum J` says (`fastScan_ok`).
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- What each outcome of the fast scan says about the specification's number on `J`. -/
def FastOK (J : Input) (p : Nat) : FastScan → Prop
  | .fail => numberValue J p false = none
  | .generic => True
  | .int v q =>
    specNum J p = some ({ negative := byte J p == 0x2d, mantissa := v, exponent := 0,
                          integral := true }, q) ∧
    isTerminator (byte J q) = true ∧ v < 10 ^ 18 ∧ q ≤ p + 27
  | .clinger sig f q =>
    specNum J p = some ({ negative := byte J p == 0x2d, mantissa := sig, exponent := -(f : Int),
                          integral := false }, q) ∧
    isTerminator (byte J q) = true ∧ sig < 10 ^ 14 ∧ q ≤ p + 27
  | .el sig e q =>
    specNum J p = some ({ negative := byte J p == 0x2d, mantissa := sig, exponent := e,
                          integral := false }, q) ∧
    isTerminator (byte J q) = true ∧ sig < 2 ^ 64 ∧ q ≤ p + 27

theorem digs_length_eq (J : Input) : ∀ (k a : Nat), (∀ j, j < k → isDigit (byte J (a + j)) = true) →
    isDigit (byte J (a + k)) = false → (digs J a).length = k
  | 0, a, _, hend => by rw [digs_nil J (by simp at hend; simp [hend])]; rfl
  | k + 1, a, hall, hend => by
    have h0 := hall 0 (by omega)
    simp only [Nat.add_zero] at h0
    have ha : a < J.bytes.size := by
      by_cases h : a < J.bytes.size
      · exact h
      · rw [byte_ge J (by omega), isDigit_zero] at h0; cases h0
    rw [digs_cons J ha h0, List.length_cons,
      digs_length_eq J k (a + 1) (fun j hj => by
        have := hall (j + 1) (by omega); rwa [show a + (j + 1) = a + 1 + j by omega] at this)
        (by rwa [show a + 1 + k = a + (k + 1) by omega])]

theorem termR_false_of (J : Input) {q : Nat} (h : isTerminator (byte J q) = false) :
    termR J false q = false := by
  simp [termR, terminatedAt, h]

theorem not_exp_of_terminator {b : UInt8} (h : isTerminator b = true) : isExpChar b = false := by
  cases hx : isExpChar b
  · rfl
  · rw [not_terminator_of_numberChar b (isNumberChar_of_exp hx)] at h; cases h

theorem not_dot_of_terminator {b : UInt8} (h : isTerminator b = true) : (b == 0x2e) = false := by
  cases hx : (b == 0x2e)
  · rfl
  · simp at hx; subst hx; simp [isTerminator, Stage2Tables.terminator] at h

theorem specExp_noexp (J : Input) (i : Nat) (h : isExpChar (byte J i) = false) :
    specExp J i = some (0, i) := by
  unfold specExp; simp [h]

theorem specFrac_nodot (J : Input) (i : Nat) (h : (byte J i == 0x2e) = false) :
    specFrac J i = some ([], i) := by
  unfold specFrac; simp [h]

theorem specFrac_dot (J : Input) (i : Nat) (h : (byte J i == 0x2e) = true) :
    specFrac J i = if (digs J (i + 1)).isEmpty then none
      else some (digs J (i + 1), i + 1 + (digs J (i + 1)).length) := by
  unfold specFrac; simp [h]

theorem digs_head (J : Input) (d : Nat) (hI0 : digs J d ≠ []) :
    digs J d = byte J d :: digs J (d + 1) := by
  have h0 := digs_get' J d 0 (List.length_pos_iff.mpr hI0)
  simp only [Nat.add_zero] at h0
  exact digs_cons J h0.1 h0.2

theorem LZ_true_of (J : Input) (d : Nat) (hI0 : digs J d ≠ []) (h0 : byte J d = 0x30)
    (h2 : 2 ≤ (digs J d).length) : LZ J d = true := by
  have hh := digs_head J d hI0
  rw [← LZ_eq J d hh, h0]
  rw [hh] at h2
  simp at h2
  have : (digs J (d + 1)).isEmpty = false := by
    cases hd : digs J (d + 1) with
    | nil => rw [hd] at h2; simp at h2
    | cons _ _ => rfl
  simp [this]

theorem LZ_false_of (J : Input) (d : Nat) (hI0 : digs J d ≠ [])
    (h : byte J d ≠ 0x30 ∨ (digs J d).length ≤ 1) : LZ J d = false := by
  have hh := digs_head J d hI0
  rw [← LZ_eq J d hh]
  rcases h with h | h
  · simp [h]
  · rw [hh] at h
    simp at h
    have : (digs J (d + 1)).isEmpty = true := by
      cases hd : digs J (d + 1) with
      | nil => rfl
      | cons _ _ => rw [hd] at h; simp at h
    simp [this]

theorem dv_append_val (A B : List UInt8) :
    decimalValue (A ++ B) = decimalValue A * 10 ^ B.length + decimalValue B := by
  rw [decimalValue_eq_dv, dv_append, dv_eq, ← decimalValue_eq_dv, ← decimalValue_eq_dv]

theorem dec_lt (J : Input) (a : Nat) : decimalValue (digs J a) < 10 ^ (digs J a).length := by
  rw [decimalValue_eq_dv]; exact dv_lt _ (digs_all J a)

/-! ## The exponent (label `6`) -/

theorem fastExp_ok (J : Input) (p d0 : Nat) (hp : p < J.bytes.size)
    (hd0 : (if (byte J p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs J d0 ≠ [])
    (hLZ : LZ J d0 = false) {F : List UInt8} {x : Nat}
    (hF : specFrac J (d0 + (digs J d0).length) = some (F, x)) (hx : isExpChar (byte J x) = true)
    (sig : Nat) (hsig : sig = decimalValue (digs J d0 ++ F)) (hsig64 : sig < 2 ^ 64)
    (base : Int) (hbase : base = -(F.length : Int)) (hxq : x + 5 ≤ p + 27) :
    FastOK J p (fastExp (byte J) sig base x) := by
  have hspecE : specExp J x =
      (let b1 := byte J (x + 1)
       let es := if isSignChar b1 then x + 2 else x + 1
       if (digs J es).isEmpty then none
       else some (if b1 == 0x2d then -(decimalValue (digs J es) : Int)
         else decimalValue (digs J es), es + (digs J es).length)) := by
    unfold specExp; simp [hx]
  unfold fastExp
  dsimp only at hspecE ⊢
  generalize hb1 : byte J (x + 1) = b1 at hspecE ⊢
  generalize hds : (if isSignChar b1 = true then x + 2 else x + 1) = ds at hspecE ⊢
  have hdsx : ds ≤ x + 2 := by rw [← hds]; split <;> omega
  by_cases hd : isDigit (byte J ds) = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]
    have hE0 : digs J ds ≠ [] := by
      have hds' : ds < J.bytes.size := by
        by_cases h : ds < J.bytes.size
        · exact h
        · rw [byte_ge J (by omega), isDigit_zero] at hd; cases hd
      rw [digs_cons J hds' hd]; simp
    have hne : (digs J ds).isEmpty = false := by simpa using hE0
    rw [if_neg (by simp [hne])] at hspecE
    -- the length of the exponent's digit run
    have key : ∀ k, k ≤ 3 → (∀ j, j < k → isDigit (byte J (ds + j)) = true) →
        isDigit (byte J (ds + k)) = false →
        FastOK J p (if (k == 3 && isDigit (byte J (ds + 3))) = true then FastScan.generic
          else if isTerminator (byte J (ds + k)) = true then
            FastScan.el sig (if (b1 == 0x2d) = true then base - (decVal (byte J) ds k : Int)
              else base + (decVal (byte J) ds k : Int)) (ds + k)
          else .fail) := by
      intro k hk3 hall hend
      have hlen := digs_length_eq J k ds hall hend
      have hk3' : (k == 3 && isDigit (byte J (ds + 3))) = false := by
        by_cases hk : k = 3
        · subst hk; simp [hend]
        · simp [hk]
      rw [if_neg (by simp [hk3']), decVal_all J ds k hlen.symm]
      by_cases ht : isTerminator (byte J (ds + k)) = true
      · rw [if_pos ht]
        refine ⟨?_, ht, hsig64, by omega⟩
        rw [specNum_some J p d0 hd0 hI0 hLZ hF hspecE, hsig, hlen]
        have hFi : (F.isEmpty && !isExpChar (byte J x)) = false := by simp [hx]
        rw [hFi]
        congr 3
        cases (b1 == 0x2d) <;> simp [hbase] <;> omega
      · rw [if_neg ht]
        have ht' : isTerminator (byte J (ds + k)) = false := by simpa using ht
        exact nv_none_of_term J p d0 false hp hd0 hI0 hF hspecE
          (by rw [hlen]; exact termR_false_of J ht')
    by_cases h1 : isDigit (byte J (ds + 1)) = true
    · by_cases h2 : isDigit (byte J (ds + 2)) = true
      · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases h3 : isDigit (byte J (ds + 3)) = true
        · simp [h3, FastOK]
        · have h3' : isDigit (byte J (ds + 3)) = false := by simpa using h3
          have := key 3 (by omega) (fun j hj => by
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · simpa using hd
            · exact h1
            · exact h2) h3'
          simpa using this
      · have h2' : isDigit (byte J (ds + 2)) = false := by simpa using h2
        simp only [h1, h2', Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
        have := key 2 (by omega) (fun j hj => by
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · simpa using hd
          · exact h1) h2'
        simpa using this
    · have h1' : isDigit (byte J (ds + 1)) = false := by simpa using h1
      simp only [h1', Bool.not_false, ite_true]
      have := key 1 (by omega) (fun j hj => by
        rcases (show j = 0 by omega) with rfl
        simpa using hd) h1'
      simpa using this
  · have hd' : isDigit (byte J ds) = false := by simpa using hd
    simp only [hd', Bool.not_false, ite_true]
    have hE : specExp J x = none := by
      rw [hspecE, digs_nil J (by simp [hd'])]; rfl
    exact nv_of_none J p false hp (specNum_exp J p d0 hd0 hF hE)

/-! ## After the integer digits (label `50`) and after the fraction digits -/

theorem fastIntTail_ok (J : Input) (p d0 : Nat) (hp : p < J.bytes.size)
    (hd0 : (if (byte J p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs J d0 ≠ [])
    (hLZ : LZ J d0 = false) (hdot : (byte J (d0 + (digs J d0).length) == 0x2e) = false)
    (v : Nat) (hv : v = decimalValue (digs J d0)) (hv18 : v < 10 ^ 18)
    (q0 : Nat) (hq0 : q0 = d0 + (digs J d0).length) (hq : q0 + 5 ≤ p + 27) :
    FastOK J p (fastIntTail (byte J) v q0) := by
  subst hq0
  have hF := specFrac_nodot J _ hdot
  unfold fastIntTail
  by_cases ht : isTerminator (byte J (d0 + (digs J d0).length)) = true
  · rw [if_pos ht]
    refine ⟨?_, ht, hv18, by omega⟩
    rw [specNum_some J p d0 hd0 hI0 hLZ hF (specExp_noexp J _ (not_exp_of_terminator ht)), hv]
    simp [not_exp_of_terminator ht]
  · rw [if_neg ht]
    have ht' : isTerminator (byte J (d0 + (digs J d0).length)) = false := by simpa using ht
    by_cases hx : isExpChar (byte J (d0 + (digs J d0).length)) = true
    · rw [if_pos hx]
      have := fastExp_ok J p d0 hp hd0 hI0 hLZ hF hx v (by rw [hv]; simp)
        (by have := pow10_19_lt; have : 10 ^ 18 < 10 ^ 19 := by decide
            omega) 0 (by simp) hq
      exact this
    · rw [if_neg hx]
      have hx' : isExpChar (byte J (d0 + (digs J d0).length)) = false := by simpa using hx
      exact nv_none_of_term J p d0 false hp hd0 hI0 hF (specExp_noexp J _ hx')
        (termR_false_of J ht')

theorem fastFracTail_ok (J : Input) (p d0 : Nat) (hp : p < J.bytes.size)
    (hd0 : (if (byte J p == 0x2d) = true then p + 1 else p) = d0) (hI0 : digs J d0 ≠ [])
    (hLZ : LZ J d0 = false) {F : List UInt8} {q0 : Nat}
    (hF : specFrac J (d0 + (digs J d0).length) = some (F, q0)) (hFne : F ≠ [])
    (long : Bool) (sig : Nat) (hsig : sig = decimalValue (digs J d0 ++ F)) (hsig64 : sig < 2 ^ 64)
    (hshort : long = false → sig < 10 ^ 14) (f : Nat) (hf : f = F.length) (hq : q0 + 5 ≤ p + 27) :
    FastOK J p (fastFracTail (byte J) long sig f q0) := by
  subst hf
  have hFi : ∀ b, (F.isEmpty && b) = false := by
    intro b; have : F.isEmpty = false := by simpa using hFne
    simp [this]
  unfold fastFracTail
  by_cases ht : isTerminator (byte J q0) = true
  · rw [if_pos ht]
    have hs := specNum_some J p d0 hd0 hI0 hLZ hF (specExp_noexp J _ (not_exp_of_terminator ht))
    rw [hFi] at hs
    cases long
    · simp only [Bool.false_eq_true, ite_false]
      refine ⟨?_, ht, hshort rfl, by omega⟩
      rw [hs, hsig]; simp
    · simp only [ite_true]
      refine ⟨?_, ht, hsig64, by omega⟩
      rw [hs, hsig]; simp
  · rw [if_neg ht]
    have ht' : isTerminator (byte J q0) = false := by simpa using ht
    by_cases hx : isExpChar (byte J q0) = true
    · rw [if_pos hx]
      exact fastExp_ok J p d0 hp hd0 hI0 hLZ hF hx sig hsig hsig64 _ rfl hq
    · rw [if_neg hx]
      have hx' : isExpChar (byte J q0) = false := by simpa using hx
      exact nv_none_of_term J p d0 false hp hd0 hI0 hF (specExp_noexp J _ hx')
        (termR_false_of J ht')

/-! ## The scan -/

theorem dec_append_lt (J : Input) (a b : Nat) :
    decimalValue (digs J a ++ digs J b) < 10 ^ ((digs J a).length + (digs J b).length) := by
  rw [decimalValue_eq_dv]
  have := dv_lt (digs J a ++ digs J b) (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact digs_all J a x h
    · exact digs_all J b x h)
  simpa using this

theorem fastScan_ok (J : Input) (p : Nat) (hp : p < J.bytes.size) :
    FastOK J p (fastScan (byte J) p) := by
  unfold fastScan
  dsimp only
  generalize hd0 : (if (byte J p == 0x2d) = true then p + 1 else p) = d
  have hdp : p ≤ d ∧ d ≤ p + 1 := by rw [← hd0]; split <;> omega
  simp only [digitRun_eq]
  have hfail : specNum J p = none → FastOK J p .fail := fun h => nv_of_none J p false hp h
  split
  · -- 16 or more integer digits
    next hA =>
    have h16 : 16 ≤ (digs J d).length := by simp at hA; omega
    have hI0 : digs J d ≠ [] := by intro h; rw [h] at h16; simp at h16
    split
    · next hz =>
      exact hfail (specNum_LZ J p d hd0 (LZ_true_of J d hI0 (by simpa using hz) (by omega)))
    · next hz =>
      have hLZ : LZ J d = false := LZ_false_of J d hI0 (Or.inl (by simpa using hz))
      have hsh := (digs_shift J 16 d h16).1
      split
      · trivial
      · next hB =>
        have hL : (digs J (d + 16)).length < 16 := by simp at hB; omega
        rw [show min 16 (digs J (d + 16)).length = (digs J (d + 16)).length by omega]
        split
        · trivial
        · next hdot =>
          split
          · trivial
          · next h2 =>
            have h2' : (digs J (d + 16)).length ≤ 2 := by omega
            have hq : d + 16 + (digs J (d + 16)).length = d + (digs J d).length := by omega
            rw [hq, decVal_all J d _ (by omega)]
            refine fastIntTail_ok J p d hp hd0 hI0 hLZ (by rw [← hq]; simpa using hdot) _ rfl ?_ _ rfl
              (by omega)
            calc decimalValue (digs J d) < 10 ^ (digs J d).length := dec_lt J d
              _ ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
  · next hA =>
    have hlt : (digs J d).length < 16 := by simp at hA; omega
    rw [show min 16 (digs J d).length = (digs J d).length by omega]
    split
    · next hB =>
      have : digs J d = [] := by simpa using hB
      exact hfail (specNum_nil J p d hd0 this)
    · next hB =>
      have hI0 : digs J d ≠ [] := by
        intro h; rw [h] at hB; simp at hB
      have hpos : 0 < (digs J d).length := List.length_pos_iff.mpr hI0
      split
      · next hC =>
        simp at hC
        exact hfail (specNum_LZ J p d hd0 (LZ_true_of J d hI0 hC.1 (by omega)))
      · next hC =>
        have hLZ : LZ J d = false := by
          apply LZ_false_of J d hI0
          by_cases h0 : byte J d = 0x30
          · right; simp [h0] at hC; omega
          · left; exact h0
        split
        · next hD =>
          rw [decVal_all J d _ rfl]
          refine fastIntTail_ok J p d hp hd0 hI0 hLZ (by simpa using hD) _ rfl ?_ _ rfl (by omega)
          calc decimalValue (digs J d) < 10 ^ (digs J d).length := dec_lt J d
            _ ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
        · next hD =>
          -- a point after the integer digits
          have hdot : (byte J (d + (digs J d).length) == 0x2e) = true := by simpa using hD
          have hFs := specFrac_dot J _ hdot
          split
          · next hE1 =>
            have hF15 : 15 - (digs J d).length ≤ (digs J (d + (digs J d).length + 1)).length := by
              simp at hE1; omega
            have hsh := (digs_shift J _ _ hF15).1
            rw [show d + (digs J d).length + 1 + (15 - (digs J d).length) = d + 16 by omega] at hsh
            split
            · trivial
            · next hB2 =>
              have hL : (digs J (d + 16)).length < 16 := by simp at hB2; omega
              rw [show min 16 (digs J (d + 16)).length = (digs J (d + 16)).length by omega]
              generalize hlim : (if (byte J d == 0x30) = true then 21 else 20) = lim
              have hlim21 : lim ≤ 21 := by rw [← hlim]; split <;> omega
              split
              · trivial
              · next hlong =>
                have hf : 16 + (digs J (d + 16)).length - (digs J d).length - 1 =
                    (digs J (d + (digs J d).length + 1)).length := by omega
                rw [hf]
                split
                · next hf0 =>
                  have : (digs J (d + (digs J d).length + 1)).isEmpty = true := by
                    simp at hf0; simp [hf0]
                  rw [this] at hFs
                  exact hfail (specNum_frac J p d hd0 (by rw [hFs]; rfl))
                · next hf0 =>
                  have hFne : digs J (d + (digs J d).length + 1) ≠ [] := by
                    intro h; rw [h] at hf0; simp at hf0
                  have hne : (digs J (d + (digs J d).length + 1)).isEmpty = false := by simpa using hFne
                  rw [hne] at hFs
                  simp only [Bool.false_eq_true, ite_false] at hFs
                  rw [decVal_all J d _ rfl, decVal_all J _ _ rfl]
                  have hq : d + 16 + (digs J (d + 16)).length =
                      d + (digs J d).length + 1 + (digs J (d + (digs J d).length + 1)).length := by
                    omega
                  rw [hq]
                  refine fastFracTail_ok J p d hp hd0 hI0 hLZ hFs hFne true _
                    (by rw [dv_append_val]) ?_ (fun h => by cases h) _ rfl (by omega)
                  rw [← dv_append_val]
                  by_cases h0 : byte J d = 0x30
                  · -- `0.` then at most 19 fraction digits
                    have h1 : (digs J d).length = 1 := by simp [h0] at hC; omega
                    have hl21 : lim = 21 := by rw [← hlim]; simp [h0]
                    have hI : digs J d = [0x30] := by
                      rw [digs_head J d hI0, h0]
                      have : digs J (d + 1) = [] := by
                        have := digs_head J d hI0
                        rw [this] at h1; simpa using h1
                      rw [this]
                    have hI0v : decimalValue (digs J d) = 0 := by rw [hI]; decide
                    have hlt := dec_lt J (d + (digs J d).length + 1)
                    have hb : 10 ^ (digs J (d + (digs J d).length + 1)).length ≤ 10 ^ 19 :=
                      Nat.pow_le_pow_right (by decide) (by omega)
                    have : decimalValue (digs J d ++ digs J (d + (digs J d).length + 1)) =
                        decimalValue (digs J (d + (digs J d).length + 1)) := by
                      rw [dv_append_val, hI0v]; simp
                    rw [this]
                    have := pow10_19_lt
                    omega
                  · have hl20 : lim = 20 := by rw [← hlim]; simp [h0]
                    have hlt := dec_append_lt J d (d + (digs J d).length + 1)
                    have hb : 10 ^ ((digs J d).length + (digs J (d + (digs J d).length + 1)).length)
                        ≤ 10 ^ 19 :=
                      Nat.pow_le_pow_right (by decide) (by omega)
                    have := pow10_19_lt
                    omega
          · next hE1 =>
            have hFlt : (digs J (d + (digs J d).length + 1)).length < 15 - (digs J d).length := by
              simp at hE1; omega
            rw [show min (15 - (digs J d).length) (digs J (d + (digs J d).length + 1)).length =
              (digs J (d + (digs J d).length + 1)).length by omega]
            split
            · next hf0 =>
              have : (digs J (d + (digs J d).length + 1)).isEmpty = true := by
                simp at hf0; simp [hf0]
              rw [this] at hFs
              exact hfail (specNum_frac J p d hd0 (by rw [hFs]; rfl))
            · next hf0 =>
              have hFne : digs J (d + (digs J d).length + 1) ≠ [] := by
                intro h; rw [h] at hf0; simp at hf0
              have hne : (digs J (d + (digs J d).length + 1)).isEmpty = false := by simpa using hFne
              rw [hne] at hFs
              simp only [Bool.false_eq_true, ite_false] at hFs
              rw [decVal_all J d _ rfl, decVal_all J _ _ rfl]
              have hlt := dec_append_lt J d (d + (digs J d).length + 1)
              have hb : 10 ^ ((digs J d).length + (digs J (d + (digs J d).length + 1)).length)
                  ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
              refine fastFracTail_ok J p d hp hd0 hI0 hLZ hFs hFne false _
                (by rw [dv_append_val]) ?_ (fun _ => ?_) _ rfl (by omega)
              · rw [← dv_append_val]; have : 10 ^ 14 < 2 ^ 64 := by decide
                omega
              · rw [← dv_append_val]; omega

end SimdJson.Proofs.Number
