import SimdJson.Exe.ReadPhase.Svc

/-!
# Read phase: the invariants

`M = inputs.stdin.length`, `C = 2^20`. The buffer at `ExeLabels.imageEnd` has `z` bytes (a
multiple of `C`), of which the first `len` hold the input read so far and the rest are zero.

* `AtGrow len z s` — at `.Lexe_grow`, about to add `C` bytes: the buffer is full
  (`len + 64 = z`), or this is the first grow (`len = z = 0`).
* `AtRead len z s` — at `.Lexe_read`, `x2 = z − len − 64 > 0` bytes of room:
  `z ≤ len + 64 + C` and `len + 64 < z`.

Both carry `Common`: the process facts that hold throughout (fd 0 at offset `len`, the break at
the buffer's end, the buffer paid for, nothing written, the heap free above the buffer) and the
memory `buffer ∗ R` for a fixed frame `R` (the tables, the stack and the rest).
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 Arm64.Process ProofLib SimdJson.Generated

/-- One mebibyte: the buffer grows by this much. -/
abbrev mib : Nat := 1048576

/-- The descriptor of standard input after `off` bytes have been read. -/
def stdinFd (off : Nat) : FdEntry :=
  { path := "", accMode := .rdonly, append := false, offset := off, kind := .stdio }

/-- The buffer's contents: the first `len` input bytes, then zeros up to `z` bytes. -/
def buf (inputs : ProcessInputs) (len z : Nat) : List (BitVec 8) :=
  inputs.stdin.take len ++ List.replicate (z - len) 0#8

/-- What holds throughout the read phase, with `len` bytes read into a `z`-byte buffer (`x20`,
    which holds `len` at the control points, is updated after the `read`, so it is not here). -/
structure Common (inputs : ProcessInputs) (sp0 : BitVec 64) (R : SepProp) (len z : Nat)
    (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = sp0
  brkStart : s.brkStart = ExeLabels.imageEnd
  trace : s.trace = []
  code : exeProgram.CodeLoaded s.mem
  stdin : s.fs.stdin = inputs.stdin
  fd0 : s.fs.fds 0#64 = some (stdinFd len)
  x19 : s.readReg64 .x19 = ExeLabels.imageEnd
  x22 : s.readReg64 .x22 = BitVec.ofNat 64 z
  brk : s.brk = ExeLabels.imageEnd + BitVec.ofNat 64 z
  physMem : s.physMemAvail + z = inputs.physMemAvail
  memory : s.mem ⊨ (ExeLabels.imageEnd ↦ₛ buf inputs len z) ∗ R
  heap : HeapFree s (ExeLabels.imageEnd + BitVec.ofNat 64 z)
  len_le : len ≤ inputs.stdin.length
  len_lt : len < 2 ^ 31
  z_mod : z % mib = 0

/-- At `.Lexe_grow`. -/
structure AtGrow (inputs : ProcessInputs) (sp0 : BitVec 64) (R : SepProp) (len z : Nat)
    (s : State) : Prop extends Common inputs sp0 R len z s where
  pc : s.pc = ExeLabels.grow
  x20 : s.readReg64 .x20 = BitVec.ofNat 64 len
  full : len + 64 = z ∨ (len = 0 ∧ z = 0)

/-- At `.Lexe_read`. -/
structure AtRead (inputs : ProcessInputs) (sp0 : BitVec 64) (R : SepProp) (len z : Nat)
    (s : State) : Prop extends Common inputs sp0 R len z s where
  pc : s.pc = ExeLabels.read
  x20 : s.readReg64 .x20 = BitVec.ofNat 64 len
  lo : z ≤ len + 64 + mib
  hi : len + 64 < z

/-- What the read phase must reach from `s`. -/
def Goal (inputs : ProcessInputs) (s : State) : Prop :=
  Finishes inputs s ∨ ∃ s', Steps exeProgram s s' ∧ AtParse inputs s'

theorem goal_of_steps {inputs : ProcessInputs} {s s1 : State} (h : Steps exeProgram s s1)
    (hg : Goal inputs s1) : Goal inputs s := by
  rcases hg with ⟨sf, hsf, hout⟩ | ⟨s', hs', hat⟩
  · exact Or.inl ⟨sf, h.trans hsf, hout⟩
  · exact Or.inr ⟨s', h.trans hs', hat⟩

/-- The process fields and the memory are as in `s`. -/
def Keeps (s sf : State) : Prop :=
  sf.mem = s.mem ∧ sf.fs = s.fs ∧ sf.brk = s.brk ∧ sf.brkStart = s.brkStart ∧
    sf.physMemAvail = s.physMemAvail ∧ sf.trace = s.trace ∧ sf.sp = s.sp

/-- Run a `SepWP` block from `s` with the frame `R`. -/
theorem run_block {target : BitVec 64} {s : State} {P R : SepProp}
    {post : State → SepProp → Prop}
    (h : SepWP exeProgram target s P post) (hm : s.mem ⊨ P ∗ R)
    (hL : exeProgram.CodeLoaded s.mem) :
    ∃ sf, Steps exeProgram s sf ∧ sf.pc = target ∧ sf.status = .Running ∧
      ∃ Pf, (sf.mem ⊨ Pf ∗ R) ∧ post sf Pf := by
  obtain ⟨sf, hst, hout⟩ := SepWP.elim h hm hL
  rcases hout with ⟨hpc, hrun, Pf, hmf, hpost⟩ | ⟨_, hoom⟩
  · exact ⟨sf, hst, hpc, hrun, Pf, hmf, hpost⟩
  · exact (not_satisfies_false_sepConj hoom).elim

/-- One instruction, outside `SepWP`. -/
theorem step_one {s : State} {inst : Instr} (hrun : s.status = .Running)
    (hfetch : exeProgram.fetch s.pc = some inst) (hL : exeProgram.CodeLoaded s.mem) :
    Steps exeProgram s (exeProgram.evalInst inst s) :=
  Steps.step (Step.exec hrun (Program.fetchMem_of_fetch hL hfetch)) (Steps.refl _)

/-! ## Helpers -/

theorem toNat_imageEnd_add {n : Nat} (h : n < 2 ^ 40) :
    (ExeLabels.imageEnd + BitVec.ofNat 64 n).toNat = 0x40e000 + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  show (0x40e000 + n % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- Cut a byte slice in three, the middle piece first. -/
theorem split3 (a : BitVec 64) (xs ys zs : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys ++ zs)) =
      ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) ∗
        ((a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length + BitVec.ofNat 64 ys.length) ↦ₛ zs)) := by
  rw [pointsToBytes_append, pointsToBytes_append, sepConj_assoc, sepConj_left_comm,
    List.length_append, BitVec.ofNat_add, BitVec.add_assoc]

theorem heapFree_of_mem {s s' : State} {a : BitVec 64} (h : HeapFree s a)
    (hp : ∀ b, s'.mem.perm b = s.mem.perm b) : HeapFree s' a :=
  fun b h1 h2 => (hp b).trans (h b h1 h2)

end SimdJson.Exe.ReadPhase
