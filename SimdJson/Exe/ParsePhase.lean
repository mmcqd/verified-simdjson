import SimdJson.Exe.ParsePhase.Stage1Call

/-!
# The executable: from `.Lexe_parse` to the end (`ParsePhaseStatement`)

From an `AtParse` state the program

1. allocates the work area with `brk` (`ParsePhase/Alloc.lean`; out of memory only when less
   than `memoryNeeded` was available),
2. lays it out and calls Stage 1 (`ParsePhase/Stage1Call.lean`), rejecting the input if Stage 1
   says it is not UTF-8 or ends inside a string (`ParsePhase/Stage1Ret.lean`),
3. calls Stage 2 (`ParsePhase/Stage2Call.lean`), rejecting the input if Stage 2 fails,
4. finds how much of the string buffer is in use (`.Lexe_used`, `ParsePhase/Walk.lean`, with
   `StringsEndStatement` for what that cut means), writes the header, the tape words and that
   much of the string buffer and exits 0 (`ParsePhase/Writes.lean`, `ParsePhase/WriteAll.lean`,
   `ParsePhase/Output.lean`).

Every path ends at the `svc` of `.Lexe_exit` (`ParsePhase/Finish.lean`).
-/

namespace SimdJson.Exe

open Arm64 ProofLib SimdJson.Generated SimdJson.Exe.ParsePhase

theorem parse_phase : ParsePhaseStatement := by
  intro h1 h2 hTS hSE inputs s hat
  obtain ⟨stk, rest, hstk, hmem⟩ := hat.memory
  have hn : inputs.stdin.length < 2 ^ 31 := hat.size
  have hwb := pp_workBase_toNat _ hn
  have hb := pp_bufferSize_bounds _ hn
  have hw : (workBase inputs.stdin.length).toNat + workBytes inputs.stdin.length ≤ 2 ^ 40 := by
    rw [hwb]; unfold workBytes; omega
  have hm : s.mem ⊨ (tablesMem ∗ ((s.sp - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗
      (ExeLabels.imageEnd ↦ₛ (inputs.stdin ++
        List.replicate (bufferSize inputs.stdin.length - inputs.stdin.length) 0#8)) ∗ rest) ∗
      emp := by
    rw [sepConj_emp]; exact hmem
  refine pp_finishes hat.code hm ?_
  refine pp_alloc inputs s _ _ inputs.stdin.length hn rfl hat.pc hat.running hat.x19 hat.x20
    hat.x22 hat.brk hat.brkStart hat.physMem hat.heap ?_
  intro t tpc trun t19 t20 t21 t22 t28 tsp ttr
  rw [← tsp]
  exact pp_stage1_seg h1 h2 hTS hSE inputs t inputs.stdin.length _ stk rest hn rfl hstk tpc trun
    t19 t20 t21 t28 (by rw [tsp]; exact hat.sp_aligned) (by rw [ttr]; exact hat.trace) hw

end SimdJson.Exe
