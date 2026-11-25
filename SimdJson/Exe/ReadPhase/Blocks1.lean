import SimdJson.Exe.ReadPhase.Defs

/-!
# Read phase: straight-line blocks

`SepWP` specs for `_start` (through `brk(0)`), the two halves of a grow (up to the `svc` of
`.Lexe_brk`; the `svc` when it succeeds through the `ret`), the set-up of a `read`, and the
`read` system call itself. Posts state the memory and process fields exactly, so the caller can
carry facts (`HeapFree`) that are not separation-logic assertions.
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

set_option linter.literalFetch false

/-- `_start` → `.Lexe_grow`. -/
theorem start_spec (s : State) (P : SepProp)
    (hpc : s.pc = 0x400000#64) (hrun : s.status = .Running) :
    SepWP exeProgram 0x40001c#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x19 = (s.brk + 4095#64) &&& 0xfffffffffffff000#64 ∧
      sf.readReg64 .x20 = 0#64 ∧ sf.readReg64 .x22 = 0#64) := by
  have hf0 := rp_fetch (pc := 0x400000#64) rp_decode_0x0
  have hf1 := rp_fetch (pc := 0x400004#64) rp_decode_0x4
  have hf2 := rp_fetch (pc := 0x400008#64) rp_decode_0x8
  have hf3 := rp_fetch (pc := 0x40000c#64) rp_decode_0xc
  have hf4 := rp_fetch (pc := 0x400010#64) rp_decode_0x10
  have hf5 := rp_fetch (pc := 0x400014#64) rp_decode_0x14
  have hf6 := rp_fetch (pc := 0x400018#64) rp_decode_0x18
  wp_step
  wp_step
  refine SepWP.step_svc_brk_query (pc := 0x400008#64) (by simp) (by simp [hrun]) hf2 (by simp)
    (by simp) ?_ (rp_svc_brk (by simp))
  simp only [BitVec.reduceAdd]
  wp_step
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps]

/-- `.Lexe_grow` → the `svc` of `.Lexe_brk`. -/
theorem grow1_spec (s : State) (P : SepProp)
    (hpc : s.pc = 0x40001c#64) (hrun : s.status = .Running) :
    SepWP exeProgram 0x400164#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x0 = s.readReg64 .x19 + (s.readReg64 .x22 + 0x100000#64) ∧
      sf.readReg64 .x9 = s.readReg64 .x19 + (s.readReg64 .x22 + 0x100000#64) ∧
      sf.readReg64 .x8 = 214#64 ∧ sf.readReg64 .x30 = 0x400028#64 ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
      sf.readReg64 .x22 = s.readReg64 .x22 + 0x100000#64) := by
  have hf0 := rp_fetch (pc := 0x40001c#64) rp_decode_0x1c
  have hf1 := rp_fetch (pc := 0x400020#64) rp_decode_0x20
  have hf2 := rp_fetch (pc := 0x400024#64) rp_decode_0x24
  have hf3 := rp_fetch (pc := 0x40015c#64) rp_decode_0x15c
  have hf4 := rp_fetch (pc := 0x400160#64) rp_decode_0x160
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps]

/-- The `svc` of `.Lexe_brk` when the break grows, through the `ret` to `.Lexe_read`. -/
theorem grow2_spec (s : State) (P : SepProp) (newBrk : BitVec 64)
    (hpc : s.pc = 0x400164#64) (hrun : s.status = .Running)
    (hx8 : s.readReg64 .x8 = 214#64) (hx0 : s.readReg64 .x0 = newBrk)
    (hx9 : s.readReg64 .x9 = newBrk) (hx30 : s.readReg64 .x30 = 0x400028#64)
    (hne : newBrk ≠ 0#64)
    (hmin : s.brkStart.toNat ≤ s.brk.toNat)
    (hle : s.brk.toNat ≤ newBrk.toNat)
    (hfit : newBrk.toNat + BRK_GUARD_GAP ≤ 2 ^ 48)
    (hcur_al : s.brk.toNat % 4096 = 0)
    (hnew_al : newBrk.toNat % 4096 = 0)
    (hmap : s.mem.canMap s.brk (newBrk.toNat - s.brk.toNat + BRK_GUARD_GAP) = true)
    (hphys : newBrk.toNat - s.brk.toNat ≤ s.physMemAvail) :
    SepWP exeProgram 0x400028#64 s P (fun sf Pf =>
      Pf = (s.brk ↦ₛ List.replicate (newBrk.toNat - s.brk.toNat) 0#8) ∗ P ∧
      sf.mem = s.mem.mapZero s.brk (newBrk.toNat - s.brk.toNat) ∧ sf.fs = s.fs ∧
      sf.brk = newBrk ∧ sf.brkStart = s.brkStart ∧
      sf.physMemAvail = s.physMemAvail - (newBrk.toNat - s.brk.toNat) ∧
      sf.trace = s.trace ∧ sf.sp = s.sp ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x400164#64) rp_decode_0x164
  have hf1 := rp_fetch (pc := 0x400168#64) rp_decode_0x168
  have hf2 := rp_fetch (pc := 0x40016c#64) rp_decode_0x16c
  have hf3 := rp_fetch (pc := 0x400170#64) rp_decode_0x170
  refine SepWP.step_svc_brk_grow_bytes hpc hrun hf0 hx8 hx0 hne hmin hle hfit hcur_al hnew_al
    hmap hphys ?_ (rp_svc_brk hx8)
  dsimp only
  simp only [BitVec.reduceAdd]
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp

/-- `.Lexe_read` → its `svc`. -/
theorem read1_spec (s : State) (P : SepProp)
    (hpc : s.pc = 0x400028#64) (hrun : s.status = .Running) :
    SepWP exeProgram 0x40003c#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x0 = 0#64 ∧
      sf.readReg64 .x1 = s.readReg64 .x19 + s.readReg64 .x20 ∧
      sf.readReg64 .x2 = s.readReg64 .x22 - s.readReg64 .x20 - 64#64 ∧
      sf.readReg64 .x8 = 63#64 ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x400028#64) rp_decode_0x28
  have hf1 := rp_fetch (pc := 0x40002c#64) rp_decode_0x2c
  have hf2 := rp_fetch (pc := 0x400030#64) rp_decode_0x30
  have hf3 := rp_fetch (pc := 0x400034#64) rp_decode_0x34
  have hf4 := rp_fetch (pc := 0x400038#64) rp_decode_0x38
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps]

/-- The `read` of `.Lexe_read`, on standard input at offset `off`. -/
theorem readsvc_spec (s : State) (F : SepProp) (bs₀ : List (BitVec 8)) (addr count : BitVec 64)
    (off : Nat)
    (hpc : s.pc = 0x40003c#64) (hrun : s.status = .Running)
    (hx8 : s.readReg64 .x8 = 63#64) (hx0 : s.readReg64 .x0 = 0#64)
    (hx1 : s.readReg64 .x1 = addr) (hx2 : s.readReg64 .x2 = count)
    (hlen : bs₀.length = count.toNat) (hfd : s.fs.fds 0#64 = some (stdinFd off))
    (hmax : count.toNat ≤ 2 ^ 20) (hva : addr.toNat + count.toNat ≤ 2 ^ 40) :
    SepWP exeProgram 0x400040#64 s ((addr ↦ₛ bs₀) ∗ F) (fun sf Pf =>
      Pf = (addr ↦ₛ ((s.fs.stdin.drop off).take count.toNat ++
        bs₀.drop ((s.fs.stdin.drop off).take count.toNat).length)) ∗ F ∧
      sf.mem = s.mem.writeBytes addr ((s.fs.stdin.drop off).take count.toNat) ∧
      sf.fs = s.fs.setFd 0#64
        (some (stdinFd (off + ((s.fs.stdin.drop off).take count.toNat).length))) ∧
      sf.readReg64 .x0 = BitVec.ofNat 64 ((s.fs.stdin.drop off).take count.toNat).length ∧
      sf.brk = s.brk ∧ sf.brkStart = s.brkStart ∧ sf.physMemAvail = s.physMemAvail ∧
      sf.trace = s.trace ∧ sf.sp = s.sp ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x40003c#64) rp_decode_0x3c
  refine SepWP.step_svc_read (fd := 0#64) hpc hrun hf0 hx8 ?_ (by decide) hx1 hx2 hlen hfd rfl rfl
    ?_ (rp_svc_read hx8) (by simp only [Arm64.MAX_RW_COUNT]; omega)
    (by simp only [Arm64.USER_VA_LIMIT]; omega) (fun h => nomatch h)
  · simp [State.readReg32, hx0]
  · dsimp only
    refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
    simp [stdinFd, FsState.fdBytes]

end SimdJson.Exe.ReadPhase
