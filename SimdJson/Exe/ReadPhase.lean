import SimdJson.Exe.ReadPhase.GrowStep
import SimdJson.Exe.ReadPhase.ReadStep

/-!
# The read phase: `_start` to `.Lexe_parse`

`read_phase : ReadPhaseStatement`. From `Started`, `_start` asks for the break and reaches
`.Lexe_grow` with an empty buffer (`start_step`); each grow adds 1 MiB or stops the process out
of memory (`grow_step`); each pass through `.Lexe_read` reads at least one byte (and goes round
again or grows), or reaches `.Lexe_parse` with the whole input, or exits with status 2
(`read_step`). The loop ends because every pass reads a byte: induction on the bytes left.

Files: `ReadPhase/Fetch` (the driver's instructions from the `++` structure of the code),
`Svc` (`exeProgram`'s system calls), `Defs` (the invariants), `Blocks1`/`Blocks2` (the
straight-line blocks, by `wp_step`), `Steps1`, `GrowStep`, `ReadMid`, `ReadStep`.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib SimdJson.Generated

namespace ReadPhase

theorem read_loop {inputs : ProcessInputs} {sp0 : BitVec 64} {stk : List (BitVec 8)}
    {rest : SepProp} (halign : sp0 &&& 0xf#64 = 0#64) (hstk : stk.length = stackOwned) :
    ∀ n len z s, inputs.stdin.length - len < n →
      AtRead inputs sp0 (tablesMem ∗ ((sp0 - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗ rest)
        len z s → Goal inputs s := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; omega
  | succ n ih =>
    intro len z s hn h
    have hlo := h.lo
    have hhi := h.hi
    rcases read_step h (fun hM s' hc hpc hx20 =>
        atParse_of_common hc hpc halign hstk hx20 (by omega) (by omega)) with
      hg | ⟨len', s', hst, hlt, hr | hgr⟩
    · exact hg
    · exact goal_of_steps hst (ih len' z s' (by have := hr.len_le; omega) hr)
    · rcases grow_step hgr with hf | ⟨s'', hst', hr'⟩
      · exact goal_of_steps hst (Or.inl hf)
      · exact goal_of_steps (hst.trans hst') (ih len' _ s'' (by have := hgr.len_le; omega) hr')

end ReadPhase

open ReadPhase in
/-- **The read phase**: from `_start`, the program exits with status 2 (input of 2 GiB or more),
    stops out of memory having had less than `memoryNeeded`, or reaches `.Lexe_parse` with the
    whole input in memory. -/
theorem read_phase : ReadPhaseStatement := by
  intro inputs s0 h
  obtain ⟨stk, rest, hstk, hm⟩ := h.memory
  obtain ⟨s1, hst1, hg⟩ := start_step h _ hm
  show Goal inputs s0
  rcases grow_step hg with hf | ⟨s2, hst2, hr⟩
  · exact goal_of_steps hst1 (Or.inl hf)
  · exact goal_of_steps (hst1.trans hst2)
      (read_loop h.sp_aligned hstk (inputs.stdin.length + 1) 0 _ s2 (by omega) hr)

end SimdJson.Exe
