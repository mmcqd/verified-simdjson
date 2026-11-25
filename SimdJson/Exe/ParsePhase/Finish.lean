import SimdJson.Exe.ParsePhase.Output
import SimdJson.Exe.ParsePhase.Fetch
import ProofLib.SepLogic.SymBlock.Tactic

/-!
# Parse phase: the exits

All paths end at the `svc` of `.Lexe_exit` (`exitSvc`) with `x8 = 94`. `pp_finishes` turns a
`SepWP` to there (with the out-of-memory fact as the `oom` condition) into `Finishes`.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated

set_option linter.literalFetch false

/-- The `svc` of `.Lexe_exit`. -/
abbrev exitSvc : BitVec 64 := 0x400154#64

/-- Ready to exit well: `x8 = 94` (`exit_group`), and the status in `x0` and the output so far
    are what `GoodExit` asks. -/
def ExitReady (inputs : ProcessInputs) (sf : State) : Prop :=
  sf.readReg64 .x8 = 94#64 ∧ GoodExit inputs (sf.readReg64 .x0) sf

/-- The out-of-memory condition of `Finishes`, as a `SepWP` `oom` assertion. -/
def oomP (inputs : ProcessInputs) : State → SepProp :=
  fun _ => ⌜inputs.physMemAvail < memoryNeeded inputs.stdin.length⌝

theorem pp_finishes {inputs : ProcessInputs} {s : State} {P R : SepProp}
    (hL : exeProgram.CodeLoaded s.mem) (hm : s.mem ⊨ P ∗ R)
    (h : SepWP exeProgram exitSvc s P (fun sf _ => ExitReady inputs sf) (oomP inputs)) :
    Finishes inputs s := by
  obtain ⟨sf, hst, hres⟩ := SepWP.elim h hm hL
  rcases hres with ⟨hpc, hrun, _, _, hx8, hgood⟩ | ⟨hoom, hmo⟩
  · have hfetch := pp_fetch (pc := 0x400154#64) pp_decode_0x154
    have hL' := hst.codeLoaded hL
    have hstep := Step.exec hrun (Program.fetchMem_of_fetch hL' (by rw [hpc]; exact hfetch))
    rw [pp_svc_exit hx8] at hstep
    refine ⟨_, hst.trans (Steps.step hstep (Steps.refl _)), Or.inl ⟨sf.readReg64 .x0, rfl, ?_⟩⟩
    exact hgood
  · unfold oomP at hmo
    rw [satisfies_pure_sepConj] at hmo
    exact ⟨sf, hst, Or.inr ⟨hoom, hmo.1⟩⟩

/-- **`.Lexe_not_json`**: with nothing written and an input that is not JSON, the program exits
    with status 1, as `Correct` asks. -/
theorem pp_not_json (inputs : ProcessInputs) (s : State) (P : SepProp)
    (hpc : s.pc = ExeLabels.not_json) (hrun : s.status = .Running)
    (htr : s.trace = []) (hsz : inputs.stdin.length < inputLimit)
    (hnone : (parseJson (toByteArray inputs.stdin)).bind toDom = none) :
    SepWP exeProgram exitSvc s P (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x400134#64) pp_decode_0x134
  have hf1 := pp_fetch (pc := 0x400138#64) pp_decode_0x138
  have hf2 := pp_fetch (pc := 0x400150#64) pp_decode_0x150
  generalize exeProgram = prog at *
  sym_block
  refine SepWP.done (by simp) (by simp [hrun]) ⟨by simp, ?_, ?_⟩
  · simp only [State.trace_setMem, State.trace_setPC, State.trace_writeReg64, htr]; rfl
  · simp only [State.trace_setMem, State.trace_setPC, State.trace_writeReg64, htr]
    have hx0 : ((((s.writeReg64 (Reg.gpr 0#5) 1#64).writeReg64 (Reg.gpr 8#5) 94#64).setPC
        (4194612#64 + 32#64)).setMem m).readReg64 Reg.x0 = 1#64 := by simp
    rw [hx0]
    exact pp_correct_reject _ hsz hnone

/-- **The success exit** (`mov x0, #0; b .Lexe_exit`): with output that `Correct` accepts for
    status 0, the program exits with status 0. -/
theorem pp_ok_exit (inputs : ProcessInputs) (s : State) (P : SepProp)
    (hpc : s.pc = 0x40012c#64) (hrun : s.status = .Running)
    (herr : ProcessOutcome.traceStreamBytes .stderr s.trace = [])
    (hok : Correct (toByteArray inputs.stdin) 0
      (toByteArray (ProcessOutcome.traceStreamBytes .stdout s.trace))) :
    SepWP exeProgram exitSvc s P (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x40012c#64) pp_decode_0x12c
  have hf1 := pp_fetch (pc := 0x400130#64) pp_decode_0x130
  have hf2 := pp_fetch (pc := 0x400150#64) pp_decode_0x150
  generalize exeProgram = prog at *
  sym_block
  refine SepWP.done (by simp) (by simp [hrun]) ⟨by simp, ?_, ?_⟩
  · simp only [State.trace_setMem, State.trace_setPC, State.trace_writeReg64]; exact herr
  · simp only [State.trace_setMem, State.trace_setPC, State.trace_writeReg64]
    have hx0 : ((((s.writeReg64 (Reg.gpr 0#5) 0#64).writeReg64 (Reg.gpr 8#5) 94#64).setPC
        (4194604#64 + 40#64)).setMem m).readReg64 Reg.x0 = 0#64 := by simp
    rw [hx0]
    exact hok

end SimdJson.Exe.ParsePhase
