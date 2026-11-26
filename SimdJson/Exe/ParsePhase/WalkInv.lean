import SimdJson.Exe.ParsePhase.WalkSteps
import SimdJson.Exe.ParsePhase.WalkPure

/-!
# Parse phase: `.Lexe_used`, the loop invariant and the exit

`WalkAt s0 tape n i acc u`: `u` is at `.Lexe_walk` with `x10` at tape word `i`, `x11` at tape word
`n - 1`, `x27 = acc`, `x14 = 'u'`, `x15 = 'd'`, and everything the walk does not clobber as it was
at the entry state `s0`. `WalkPost` is what the routine guarantees on return.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

set_option linter.literalFetch false

/-- The registers `.Lexe_used` writes. -/
def walkClobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x27]

theorem pp_not_clobber {r : Reg} (h : r ∉ walkClobbers) :
    r ≠ .gpr 10#5 ∧ r ≠ .gpr 11#5 ∧ r ≠ .gpr 12#5 ∧ r ≠ .gpr 13#5 ∧ r ≠ .gpr 14#5 ∧
      r ≠ .gpr 15#5 ∧ r ≠ .gpr 27#5 := by
  simp only [walkClobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- At `.Lexe_walk`, at tape index `i`, with `acc` the largest string end so far. -/
structure WalkAt (s0 : State) (tape : BitVec 64) (n i acc : Nat) (u : State) : Prop where
  pc : u.pc = ExeLabels.walk
  run : u.status = .Running
  x10 : u.readReg64 .x10 = tape + BitVec.ofNat 64 (8 * i)
  x11 : u.readReg64 .x11 = tape + BitVec.ofNat 64 (8 * (n - 1))
  x14 : u.readReg64 .x14 = 0x75#64
  x15 : u.readReg64 .x15 = 0x64#64
  x27 : u.readReg64 .x27 = BitVec.ofNat 64 acc
  trace : u.trace = s0.trace
  sp : u.sp = s0.sp
  regs : ∀ r : Reg, r ∉ walkClobbers → u.readReg64 r = s0.readReg64 r

/-- What `.Lexe_used` guarantees on return (from the entry state `s0`): the memory assertion is
    the one it started with, `x27 = e`, and the trace, `sp` and every register it does not
    clobber are unchanged. -/
def WalkPost (s0 : State) (P : SepProp) (e : Nat) (sf : State) (Pf : SepProp) : Prop :=
  Pf = P ∧ sf.readReg64 .x27 = BitVec.ofNat 64 e ∧ sf.trace = s0.trace ∧ sf.sp = s0.sp ∧
    ∀ r : Reg, r ∉ walkClobbers → sf.readReg64 r = s0.readReg64 r

/-- Continue from the current state through a predicate it satisfies. -/
theorem pp_wp_of {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} (Q : State → Prop) (hQ : Q s)
    (h : ∀ u, Q u → SepWP prog tgt u P post oom) : SepWP prog tgt s P post oom :=
  h s hQ

theorem pp_ofNat_8_succ (i : Nat) :
    BitVec.ofNat 64 (8 * i) + 8#64 = BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]

/-- **The exit** (`x10 ≥ x11`): `cmp; b.hs .Lexe_walked; ret`. -/
theorem pp_walk_exit (s0 u : State) (P : SepProp) (tape : BitVec 64) (n i acc : Nat)
    (hu : WalkAt s0 tape n i acc u)
    (hge : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) = true) :
    SepWP exeProgram (s0.readReg64 .x30) u P (WalkPost s0 P acc) := by
  have hf0 := pp_fetch_tail (pc := 0x403ca8#64) ppt_decode_0x18
  have hf1 := pp_fetch_tail (pc := 0x403cac#64) ppt_decode_0x1c
  have hf2 := pp_fetch_tail (pc := 0x403cf4#64) ppt_decode_0x64
  have hpc := hu.pc
  have hrun := hu.run
  have h10 := hu.x10
  have h11 := hu.x11
  have h27 := hu.x27
  have h30 : u.readReg64 .x30 = s0.readReg64 .x30 := hu.regs _ (by simp [walkClobbers])
  generalize tape + BitVec.ofNat 64 (8 * (n - 1)) = b at *
  generalize tape + BitVec.ofNat 64 (8 * i) = a at *
  generalize exeProgram = prog at *
  sym_block 3
  refine SepWP.done (by simp [h30]) (by simp [hrun]) ⟨rfl, by simp [h27], by simp [hu.trace],
    by simp [hu.sp], ?_⟩
  intro r hr
  simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setPState]
  exact hu.regs r hr

end SimdJson.Exe.ParsePhase
