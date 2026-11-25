import SimdJson.Proofs.Number.Fast

/-!
# The kernel's number parsers compute the specification's number rule

* `generic_number_correct`: the generic parser (`.Lnum_generic`) is `numberValue`.
* `fast_number_correct`: the fast parser (macro `NUMBER`) agrees with `numberValue` whatever the
  padding holds.

Both take the arithmetic (`ElInlineCorrectStatement`, `ElGeneralCorrectStatement`) and the exact
fallback (`ExactFallbackCorrectStatement`) as hypotheses. The specification's number rule is
restated by positions in `Number/Spec.lean` (`specNum`, `numberValue_eq_spec`).
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Format SimdJson.Proofs.Number

theorem generic_number_correct
    (hGeneral : ElGeneralCorrectStatement) (hFallback : ExactFallbackCorrectStatement) :
    GenericNumberCorrectStatement := by
  intro inp p root hp hsize
  have hterm : ∀ q, (if root = true then rootTerminatedAt inp q else terminatedAt inp q) =
      termR inp root q := fun _ => rfl
  rcases genScan_ok inp p root hp with ⟨hg, hnv⟩ | ⟨n, q, T, hs, hT, hn, hg⟩ |
    ⟨n, q, V, F, sig, fe, cnt, X, a, eneg, hs, hT, hn, hInv, hfe, hFl, ha, hg⟩
  · unfold genericNumber; rw [hg, hnv]
  · rw [numberValue_eq_spec inp p root hp, hs]
    simp only [Option.bind_some, hterm, hT, ite_true]
    unfold genericNumber; rw [hg]; subst hn
    exact int_branch _ T
  · rw [numberValue_eq_spec inp p root hp, hs]
    simp only [Option.bind_some, hterm, hT, ite_true]
    obtain ⟨rest, hrun⟩ := parseNumber_run_of_spec inp p hp hs
    have hfb := hFallback inp p n rest hp hsize hrun
    unfold genericNumber; rw [hg]; subst hn
    simp only at hfb ⊢
    unfold toDomNumber
    simp only [Bool.false_eq_true, ite_false]
    exact float_branch hGeneral inp p _ V F sig fe cnt X a eneg hInv hfe (by omega) ha hfb

theorem fast_number_correct
    (hInline : ElInlineCorrectStatement) (hGeneral : ElGeneralCorrectStatement)
    (hFallback : ExactFallbackCorrectStatement) :
    FastNumberCorrectStatement := by
  intro inp pad p hp hsize hpad
  rw [bufByte_eq_ext]
  have hpJ : p < (ext inp pad).bytes.size := by rw [ext_size]; omega
  have hok := fastScan_ok (ext inp pad) p hpJ
  unfold fastNumber
  generalize fastScan (byte (ext inp pad)) p = fs at hok ⊢
  cases fs with
  | fail => exact numberValue_none_of_ext inp pad p hp hok
  | generic => trivial
  | int v q =>
    obtain ⟨hs, ht, hv, hq⟩ := hok
    exact emit_ok inp pad p hp hpad hs ht hq _ (fun _ => toDom_int _ v hv)
  | clinger sig f q =>
    obtain ⟨hs, ht, hsig, hq⟩ := hok
    exact emit_ok inp pad p hp hpad hs ht hq _ (fun _ => toDom_clinger _ sig f hsig)
  | el sig e q =>
    obtain ⟨hs, ht, hsig, hq⟩ := hok
    simp only
    by_cases hqn : q < inp.bytes.size
    · have hsI := specNum_local (ext inp pad) inp p q (by rw [ext_size]; omega) hqn
        (byte_agree inp pad q hqn) hs
      obtain ⟨rest, hrun⟩ := parseNumber_run_of_spec inp p hp hsI
      have hfb := hFallback inp p _ rest hp hsize hrun
      rw [elFast_eq hInline hGeneral inp p _ sig e hsig hfb]
      cases hd : decimalToBinary64 (byte (ext inp pad) p == 0x2d) sig e with
      | some bits =>
        simp only
        exact emit_ok inp pad p hp hpad hs ht hq _ (fun _ => by unfold toDomNumber; simp [hd])
      | none =>
        simp only
        rw [numberValue_eq_spec inp p false hp, hsI]
        simp only [Option.bind_some]
        unfold toDomNumber
        simp [hd]
    · cases elFast inp p (byte (ext inp pad) p == 0x2d) sig e with
      | some bits =>
        simp only
        exact emit_ok inp pad p hp hpad hs ht hq _ (fun h => absurd h hqn)
      | none =>
        simp only
        exact (emit_ok inp pad p hp hpad hs ht hq (.int 0) (fun h => absurd h hqn)).2.2.2.2
          (by omega)

end SimdJson.Model.Stage2
