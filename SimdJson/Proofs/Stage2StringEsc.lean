import SimdJson.Proofs.StringFin.Path

/-!
# `.Lstring_slow`: the contract (`StringSlowStatement`)

`string_slow_entry` splits the routine: a sentinel closing entry rejects, a string without
escape goes to `.Lstring_copy_long` (`copy_long`, as in `string_slow_noescape`), and a string with
an escape goes through the escape loop (`sf_esc`). The two pure facts about the loop's model
`slowString` (`SlowStringCorrectStatement`, `SlowStringBoundedStatement`) are hypotheses.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts stringAt)

/-- **`.Lstring_slow`** meets its contract, given the two pure facts about the escape loop. -/
theorem string_slow
    (hDec : SimdJson.Model.Stage2.SlowStringCorrectStatement)
    (hBnd : SimdJson.Model.Stage2.SlowStringBoundedStatement) : StringSlowStatement := by
  intro base c entry cont σ d s r p hwf hcont hinv hpc hx2 hp hquote hx9 hx11 hx12 hroom hret
  refine string_slow_entry base c entry cont σ d s r p hwf hcont hinv hpc hx2 hx11 ?_ ?_ ?_
  · intro hk
    have : stringAt (inputOf c.input) σ p = none := by
      unfold stringAt; exact dif_neg hk
    rw [this] at hret
    exact hret
  · intro hk hb s' hpc' hk'
    have hq : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k (by omega), if_pos hk]; simp [Array.getD, hk]
    have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 σ.k hk
    have h8 := hinv.x8
    simp only [InvExceptPC, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ (show Reg.x8 ≠ Reg.x2 by decide)] at h8
    have hle : (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat := by rw [hq]; omega
    obtain ⟨hlen, hx12'⟩ := hx12 hk hle
    rw [hq] at hlen hx12'
    refine copy_long base c entry cont σ d s' r p hwf hcont
      (invExceptPC_congr _ hcont hinv hk') hpc' (by rw [hk'.2.2.1 _ (by simp)]; exact hx2) hk hp
      (by rw [hk'.2.2.1 _ (by simp)]; exact hx9) hlen
      (by rw [hk'.2.2.1 _ (by simp)]; exact hx12') hb hroom
      (by rw [hk'.2.2.1 _ (by simp)]; exact hret)
  · intro hk hb s' hpc' hk'
    exact sf_esc hDec hBnd base c entry cont σ d s r p hwf hcont hinv hx2 hp hquote hx9 hx11 hroom hret
      hk hb s' hpc' hk'

end SimdJson.Stage2
