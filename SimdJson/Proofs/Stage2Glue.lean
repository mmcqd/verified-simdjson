import SimdJson.Proofs.Stage2Interface

/-!
# Stage 2: assembling the pieces

* `stage2_refines`: the 17 handler statements and `StartStatement` give `Stage2RefinesStatement`
  (induction on the model's `Result` derivation: `continues_of_result`).
* `stage2_correct_of_parts`: the refinement, `ModelCorrectStatement` and `RunResultStatement`
  give `Stage2CorrectStatement`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte run)

/-- Value classes are `0 .. 8`. -/
theorem valueClass_lt (b : Nat) : Stage2Tables.valueClass b < 9 := by
  unfold Stage2Tables.valueClass
  repeat' split
  all_goals omega

theorem classAt_cases (inp : Input) (p : Nat) :
    classAt inp p ∈ [0] ∨ classAt inp p ∈ [1, 8] ∨ classAt inp p ∈ [2] ∨
    classAt inp p ∈ [3, 4, 5] ∨ classAt inp p ∈ [6] ∨ classAt inp p ∈ [7] := by
  have h : classAt inp p < 9 := valueClass_lt _
  generalize classAt inp p = x at *
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Every outcome the model finishes from finishes correctly, given all handler statements. -/
theorem continues_of_result
    (hArrBad : ArrBadStatement) (hArrNumber : ArrNumberStatement) (hArrString : ArrStringStatement)
    (hArrLiteral : ArrLiteralStatement) (hArrOpenArray : ArrOpenArrayStatement)
    (hArrOpenObject : ArrOpenObjectStatement)
    (hObjBad : ObjBadStatement) (hObjNumber : ObjNumberStatement) (hObjString : ObjStringStatement)
    (hObjLiteral : ObjLiteralStatement) (hObjOpenArray : ObjOpenArrayStatement)
    (hObjOpenObject : ObjOpenObjectStatement)
    (hArrCont : ArrContStatement) (hObjCont : ObjContStatement)
    (hArrClose : ArrCloseStatement) (hObjClose : ObjCloseStatement) (hDocEnd : DocEndStatement)
    (base : BitVec 64) (c : Call) (entry : State) (hwf : c.WellFormed)
    {o : Outcome} {r : Option (Array UInt64 × Array UInt8)}
    (hres : Result (inputOf c.input) o r) : Continues base c entry r o := by
  induction hres with
  | fail =>
    intro ctl' σ' d' s' hreach _
    cases hreach
  | done =>
    intro ctl' σ' d' s' hreach _
    cases hreach
  | @next ctl σ r hstep ih =>
    intro ctl' σ' d' s' hreach hinv
    cases hreach with
    | later hreach' => exact ih ctl' σ' d' s' hreach' hinv
    | here =>
      cases ctl with
      | arrValue p =>
        rcases classAt_cases (inputOf c.input) p with h | h | h | h | h | h
        · exact hArrBad base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
        · exact hArrNumber base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
        · exact hArrString base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
        · exact hArrLiteral base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
        · exact hArrOpenArray base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
        · exact hArrOpenObject base c entry (.arrValue p) σ d' s' r hwf h hinv hstep ih
      | objValue p =>
        rcases classAt_cases (inputOf c.input) p with h | h | h | h | h | h
        · exact hObjBad base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
        · exact hObjNumber base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
        · exact hObjString base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
        · exact hObjLiteral base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
        · exact hObjOpenArray base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
        · exact hObjOpenObject base c entry (.objValue p) σ d' s' r hwf h hinv hstep ih
      | arrCont => exact hArrCont base c entry _ σ d' s' r hwf rfl hinv hstep ih
      | objCont => exact hObjCont base c entry _ σ d' s' r hwf rfl hinv hstep ih
      | arrClose => exact hArrClose base c entry _ σ d' s' r hwf rfl hinv hstep ih
      | objClose => exact hObjClose base c entry _ σ d' s' r hwf rfl hinv hstep ih
      | docEnd => exact hDocEnd base c entry _ σ d' s' r hwf rfl hinv hstep ih

/-- All handler statements and the start statement together give the refinement. -/
theorem stage2_refines
    (hArrBad : ArrBadStatement) (hArrNumber : ArrNumberStatement) (hArrString : ArrStringStatement)
    (hArrLiteral : ArrLiteralStatement) (hArrOpenArray : ArrOpenArrayStatement)
    (hArrOpenObject : ArrOpenObjectStatement)
    (hObjBad : ObjBadStatement) (hObjNumber : ObjNumberStatement) (hObjString : ObjStringStatement)
    (hObjLiteral : ObjLiteralStatement) (hObjOpenArray : ObjOpenArrayStatement)
    (hObjOpenObject : ObjOpenObjectStatement)
    (hArrCont : ArrContStatement) (hObjCont : ObjContStatement)
    (hArrClose : ArrCloseStatement) (hObjClose : ObjCloseStatement) (hDocEnd : DocEndStatement)
    (hStart : StartStatement) : Stage2RefinesStatement := by
  intro base c entry idxData tapeData strData stackData r hwf hentry hidx hstr hstack hres
  exact hStart base c entry idxData tapeData strData stackData r hwf hentry hidx hstr hstack hres
    (continues_of_result hArrBad hArrNumber hArrString hArrLiteral hArrOpenArray hArrOpenObject
      hObjBad hObjNumber hObjString hObjLiteral hObjOpenArray hObjOpenObject
      hArrCont hObjCont hArrClose hObjClose hDocEnd base c entry hwf hres)

/-- The tape image of an output that agrees with the model's `tape` and `str`. -/
theorem tapeImage_of_agrees {tape : Array UInt64} {str : Array UInt8}
    {tapeData : Nat → BitVec 64} {strData : List (BitVec 8)}
    (htape : ∀ i (h : i < tape.size), tapeData i = (tape[i]).toBitVec)
    (hstr : ∀ i (h : i < str.size), strData[i]? = some (str[i]).toBitVec) :
    (tapeImage tapeData strData tape.size).words = tape ∧
    (tapeImage tapeData strData tape.size).strbuf.data.extract 0 str.size = str := by
  have hlen : str.size ≤ strData.length := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have := hstr strData.length hlt
    rw [List.getElem?_eq_none (Nat.le_refl _)] at this
    cases this
  constructor
  · apply Array.ext
    · simp [tapeImage]
    · intro i h1 h2
      simp only [tapeImage, Array.getElem_map, Array.getElem_range]
      rw [htape i h2]
  · apply Array.ext
    · simp [tapeImage]
      omega
    · intro i h1 h2
      simp only [tapeImage, Array.getElem_extract, List.getElem_toArray, List.getElem_map]
      have := hstr i h2
      rw [List.getElem?_eq_getElem (by omega)] at this
      simp only [Nat.zero_add]
      rw [Option.some.inj this]

/-- The refinement, the model's correctness and the fuel bound give the final theorem. -/
theorem stage2_correct_of_parts (hRefines : Stage2RefinesStatement)
    (hModel : SimdJson.Model.Stage2.ModelCorrectStatement)
    (hRun : SimdJson.Model.Stage2.RunResultStatement) : Stage2CorrectStatement := by
  intro base c entry idxData tapeData strData stackData hwf hentry hidx hstr hstack
  have h := hRefines base c entry idxData tapeData strData stackData (run (inputOf c.input))
    hwf hentry hidx hstr hstack (hRun _)
  unfold Run at h
  refine SepWP.mono h ?_
  intro final mem _ _ hpost
  obtain ⟨idxData', tapeData', strData', stackData', hmem, hlen, hslen, hres, hhold, hregs⟩ :=
    hpost
  refine ⟨idxData', tapeData', strData', stackData', hmem, hlen, hslen, ?_, hhold, hregs⟩
  have hM := hModel c.input hwf.size_lt_2GiB hwf.utf8 hwf.strings_closed
  unfold Stage2Correct
  split
  · rename_i v hv
    rw [hv] at hM
    obtain ⟨tape, str, hrun, hdec⟩ := hM
    rw [hrun] at hres
    obtain ⟨hret, htape, hstr'⟩ := hres
    refine ⟨tape.size, hret, ?_⟩
    obtain ⟨hw, hs⟩ := tapeImage_of_agrees htape hstr'
    have := hdec (tapeImage tapeData' strData' tape.size).strbuf hs
    unfold TapeImage.Holds
    generalize tapeImage tapeData' strData' tape.size = img at hw this ⊢
    cases img
    dsimp only at hw
    subst hw
    exact this
  · rename_i hv
    rw [hv] at hM
    rw [hM] at hres
    exact hres

end SimdJson.Stage2
