import SimdJson.Proofs.ModelCorrect.Steps

/-!
# The specification, one level at a time, with the number conversion folded in
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- `parseValue` followed by `toDom`. -/
def pv (f : Nat) (l : List UInt8) : Option (DomValue × List UInt8) :=
  match parseValue f l with
  | none => none
  | some (v, r) => (toDom v).map (·, r)

/-- `parseElements` followed by `toDomElements`. -/
def pe (f : Nat) (l : List UInt8) : Option (List DomValue × List UInt8) :=
  match parseElements f l with
  | none => none
  | some (vs, r) => (toDomElements toDomNumber vs).map (·, r)

/-- `parseMembers` followed by `toDomMembers`. -/
def pm (f : Nat) (l : List UInt8) : Option (List (List UInt8 × DomValue) × List UInt8) :=
  match parseMembers f l with
  | none => none
  | some (ms, r) => (toDomMembers toDomNumber ms).map (·, r)

theorem toDom_array (vs : List Json) :
    toDom (.array vs) = (toDomElements toDomNumber vs).map .array := by
  simp [toDom, toDomWith]

theorem toDom_object (ms : List (List UInt8 × Json)) :
    toDom (.object ms) = (toDomMembers toDomNumber ms).map .object := by
  simp [toDom, toDomWith]

theorem pv_arr (f : Nat) (t : List UInt8) :
    pv (f + 1) (0x5b :: t) = match skipWs t with
      | [] => none
      | c :: r => if c = 0x5d then some (.array [], r)
          else (pe f (c :: r)).map (fun x => (.array x.1, x.2)) := by
  simp only [pv, parseValue]
  simp (config := { decide := true }) only [ite_true, ite_false, beq_self_eq_true]
  cases skipWs t with
  | nil => rfl
  | cons c r =>
    simp only
    by_cases hc : c = 0x5d
    · simp [hc, toDom_array, toDomElements]
    · simp only [hc, beq_iff_eq, ite_false, pe]
      cases parseElements f (c :: r) with
      | none => rfl
      | some x =>
        obtain ⟨vs, r'⟩ := x
        simp only [Option.map_some, toDom_array]
        cases toDomElements toDomNumber vs <;> rfl

theorem pv_obj (f : Nat) (t : List UInt8) :
    pv (f + 1) (0x7b :: t) = match skipWs t with
      | [] => none
      | c :: r => if c = 0x7d then some (.object [], r)
          else (pm f (c :: r)).map (fun x => (.object x.1, x.2)) := by
  simp only [pv, parseValue]
  simp (config := { decide := true }) only [ite_true, ite_false, beq_self_eq_true]
  cases skipWs t with
  | nil => rfl
  | cons c r =>
    simp only
    by_cases hc : c = 0x7d
    · simp [hc, toDom_object, toDomMembers]
    · simp only [hc, beq_iff_eq, ite_false, pm]
      cases parseMembers f (c :: r) with
      | none => rfl
      | some x =>
        obtain ⟨ms, r'⟩ := x
        simp only [Option.map_some, toDom_object]
        cases toDomMembers toDomNumber ms <;> rfl

theorem pv_str (f : Nat) (t : List UInt8) :
    pv (f + 1) (0x22 :: t) = (parseStringBody t).map (fun x => (.string x.1, x.2)) := by
  simp only [pv, parseValue]
  simp (config := { decide := true }) only [ite_true, ite_false, beq_self_eq_true]
  cases parseStringBody t with
  | none => rfl
  | some x => rfl

theorem pv_lit (f : Nat) (b : UInt8) (t : List UInt8) (lit : List UInt8) (v : DomValue)
    (h : (b = 0x74 ∧ lit = [0x72, 0x75, 0x65] ∧ v = .bool true) ∨
      (b = 0x66 ∧ lit = [0x61, 0x6c, 0x73, 0x65] ∧ v = .bool false) ∨
      (b = 0x6e ∧ lit = [0x75, 0x6c, 0x6c] ∧ v = .null)) :
    pv (f + 1) (b :: t) = (dropPrefix lit t).map (fun r => (v, r)) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [pv, parseValue]
    simp (config := { decide := true }) only [ite_true, ite_false, beq_self_eq_true]
    cases dropPrefix _ t <;> rfl

theorem pv_num (f : Nat) (b : UInt8) (t : List UInt8)
    (h : b ≠ 0x7b ∧ b ≠ 0x5b ∧ b ≠ 0x22 ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6e) :
    pv (f + 1) (b :: t) = match parseNumber (b :: t) with
      | none => none
      | some (n, r) => (toDomNumber n).map (fun d => (.number d, r)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [pv, parseValue, beq_iff_eq, h1, h2, h3, h4, h5, h6, ite_false]
  cases parseNumber (b :: t) with
  | none => rfl
  | some x =>
    obtain ⟨n, r⟩ := x
    simp only [Option.map_some, toDom, toDomWith]
    cases toDomNumber n <;> rfl

theorem pe_succ (f : Nat) (l : List UInt8) :
    pe (f + 1) l = match pv f l with
      | none => none
      | some (d, s) => match skipWs s with
        | [] => none
        | c :: rest => if c = 0x5d then some ([d], rest)
          else if c = 0x2c then (pe f (skipWs rest)).map (fun x => (d :: x.1, x.2))
          else none := by
  simp only [pe, parseElements, pv]
  cases parseValue f l with
  | none => rfl
  | some x =>
    obtain ⟨v, s⟩ := x
    simp only
    cases hv : toDom v with
    | none =>
      simp only [Option.map_none]
      cases skipWs s with
      | nil => rfl
      | cons c rest =>
        have hv' : toDomWith toDomNumber v = none := hv
        simp only
        by_cases hc : c = 0x5d
        · simp [hc, toDomElements, hv']
        · by_cases hc2 : c = 0x2c
          · simp only [hc, hc2, beq_iff_eq, ite_false, ite_true]
            cases parseElements f (skipWs rest) with
            | none => rfl
            | some y => simp [toDomElements, hv']
          · simp [hc, hc2]
    | some d =>
      simp only [Option.map_some]
      cases skipWs s with
      | nil => rfl
      | cons c rest =>
        simp only
        by_cases hc : c = 0x5d
        · simp [hc, toDomElements, show toDomWith toDomNumber v = some d from hv]
        · simp only [hc, beq_iff_eq, ite_false]
          by_cases hc2 : c = 0x2c
          · simp only [hc2, ite_true]
            cases parseElements f (skipWs rest) with
            | none => rfl
            | some y =>
              obtain ⟨vs, r⟩ := y
              simp only [Option.map_some, toDomElements, show toDomWith toDomNumber v = some d from hv]
              cases toDomElements toDomNumber vs <;> rfl
          · simp [hc2]

theorem pm_succ (f : Nat) (q : UInt8) (t : List UInt8) :
    pm (f + 1) (q :: t) = if q ≠ 0x22 then none else
      match parseStringBody t with
      | none => none
      | some (key, s) => match skipWs s with
        | [] => none
        | c :: rest => if c ≠ 0x3a then none else
          match pv f (skipWs rest) with
          | none => none
          | some (d, s2) => match skipWs s2 with
            | [] => none
            | e :: rest2 => if e = 0x7d then some ([(key, d)], rest2)
              else if e = 0x2c then (pm f (skipWs rest2)).map (fun x => ((key, d) :: x.1, x.2))
              else none := by
  by_cases hq : q = 0x22
  · subst hq
    simp only [pm, parseMembers, bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq,
      not_true_eq_false]
    cases parseStringBody t with
    | none => rfl
    | some x =>
      obtain ⟨key, s⟩ := x
      simp only
      cases skipWs s with
      | nil => rfl
      | cons c rest =>
        simp only
        by_cases hc : c = 0x3a
        · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ite_false, not_true_eq_false, pv]
          cases parseValue f (skipWs rest) with
          | none => rfl
          | some y =>
            obtain ⟨v, s2⟩ := y
            simp only
            cases hv : toDom v with
            | none =>
              simp only [Option.map_none]
              cases skipWs s2 with
              | nil => rfl
              | cons e rest2 =>
                have hv' : toDomWith toDomNumber v = none := hv
                simp only
                by_cases he : e = 0x7d
                · simp [he, toDomMembers, hv']
                · by_cases he2 : e = 0x2c
                  · simp only [he, he2, beq_iff_eq, ite_false, ite_true]
                    cases parseMembers f (skipWs rest2) with
                    | none => rfl
                    | some z => simp [toDomMembers, hv']
                  · simp [he, he2]
            | some d =>
              simp only [Option.map_some]
              cases skipWs s2 with
              | nil => rfl
              | cons e rest2 =>
                simp only
                by_cases he : e = 0x7d
                · simp [he, toDomMembers, show toDomWith toDomNumber v = some d from hv]
                · simp only [he, beq_iff_eq, ite_false]
                  by_cases he2 : e = 0x2c
                  · simp only [he2, ite_true]
                    cases parseMembers f (skipWs rest2) with
                    | none => rfl
                    | some z =>
                      obtain ⟨ms, r⟩ := z
                      simp only [Option.map_some, toDomMembers,
                        show toDomWith toDomNumber v = some d from hv]
                      cases toDomMembers toDomNumber ms <;> rfl
                  · simp [he2]
        · simp [hc]
  · simp [pm, parseMembers, hq]

/-! ## The model's dispatch on the first byte -/

theorem valueClass_eq (b : UInt8) : Stage2Tables.valueClass b.toNat =
    if isDigit b then 1 else if b = 0x22 then 2 else if b = 0x74 then 3 else if b = 0x66 then 4
    else if b = 0x6e then 5 else if b = 0x5b then 6 else if b = 0x7b then 7
    else if b = 0x2d then 8 else 0 := by
  simp only [Stage2Tables.valueClass, isDigit, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
  rfl

end SimdJson.Proofs.ModelCorrect
