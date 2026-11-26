import ProofLib.CoreLemmas
import SimdJson.Exe.Interface

/-! The kernels' words are inside `exeProgram`, at `ExeLabels.stage1` and `ExeLabels.stage2`. -/

namespace SimdJson.Exe.Kernels

open Arm64 Arm64.Process ProofLib SimdJson.Generated

/-- A program built from `A ++ W ++ C` holds `W` right after `A`. -/
theorem hasWords_mid {base addr : BitVec 64} {L A W C : List (BitVec 32)}
    {svc : State → State} (hL : L = A ++ W ++ C)
    (hoff : (addr - base).toNat = 4 * A.length)
    (hlen : 4 * (A.length + W.length) ≤ 2 ^ 64) :
    (Program.ofWords base L (svc := svc)).hasWords addr W := by
  unfold Program.hasWords Program.hasWordsOff
  have hb : (Program.ofWords base L (svc := svc)).base = base := rfl
  rw [hb, hoff]
  refine ⟨by omega, fun i hi => ?_, ⟨rfl, rfl⟩⟩
  rw [Program.readWordOff_eq_some_iff _ _ _ (by omega)]
  have hc : (Program.ofWords base L (svc := svc)).code = L.flatMap Program.wordToBytesLE := rfl
  have hai : A.length + i < L.length := by subst hL; simp; omega
  have hw : L[A.length + i]'hai = W[i]'hi := by
    subst hL
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_append_right (by omega)]
    simp
  have key : ∀ r, r < 4 → (L.flatMap Program.wordToBytesLE)[4 * A.length + 4 * i + r]? =
      some ((W[i]'hi).extractLsb' (8 * r) 8) := by
    intro r hr
    have := Program.getElem?_flatMap_wordToBytesLE L (A.length + i) r hai hr
    rw [hw] at this
    rw [← this]; congr 1; omega
  rw [hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using key 0 (by omega)
  · simpa using key 1 (by omega)
  · simpa using key 2 (by omega)
  · simpa using key 3 (by omega)

theorem exe_hasWords_stage1 : exeProgram.hasWords ExeLabels.stage1 stage1Words :=
  hasWords_mid (A := exeDriverWords) (C := exeGapWords ++ stage2Words ++ exeTailWords)
    (by unfold exeCodeWords; simp only [List.append_assoc])
    (by decide +kernel) (by decide +kernel)

theorem exe_hasWords_stage2 : exeProgram.hasWords ExeLabels.stage2 stage2Words :=
  hasWords_mid (A := exeDriverWords ++ stage1Words ++ exeGapWords) (C := exeTailWords)
    (by unfold exeCodeWords; rfl)
    (by decide +kernel) (by decide +kernel)

theorem exe_noExtern : ∀ pc, exeProgram.externAt? pc = none := fun _ => rfl

end SimdJson.Exe.Kernels
