import SimdJson.Exe.ReadPhase.ReadMid

/-!
# Read phase: one pass through `.Lexe_read`

After the `read` the program is at `.Lexe_parse` with the whole input (`r = 0`), exits with
status 2 (2 GiB or more), or is back at `.Lexe_grow` / `.Lexe_read` with more input. (The
`.Lexe_io_error` branch is not taken: a read from standard input never fails in the model.)
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 Arm64.Process ProofLib SimdJson.Generated

/-- `Common` survives a block that keeps the process fields and `x19`, `x22`. -/
theorem common_transfer {inputs : ProcessInputs} {sp0 : BitVec 64} {R : SepProp} {len z : Nat}
    {s s' : State} (hc : Common inputs sp0 R len z s) (hk : Keeps s s')
    (hrun : s'.status = .Running) (hst : Steps exeProgram s s')
    (h19 : s'.readReg64 .x19 = s.readReg64 .x19) (h22 : s'.readReg64 .x22 = s.readReg64 .x22) :
    Common inputs sp0 R len z s' := by
  obtain ⟨hmem, hfs, hbrk, hbs, hph, htr, hsp⟩ := hk
  exact
    { running := hrun, sp := hsp.trans hc.sp, brkStart := hbs.trans hc.brkStart,
      trace := htr.trans hc.trace, code := hst.codeLoaded hc.code,
      stdin := by rw [hfs]; exact hc.stdin, fd0 := by rw [hfs]; exact hc.fd0,
      x19 := h19.trans hc.x19, x22 := h22.trans hc.x22, brk := hbrk.trans hc.brk,
      physMem := by rw [hph]; exact hc.physMem, memory := by rw [hmem]; exact hc.memory,
      heap := heapFree_of_mem hc.heap (fun b => by rw [hmem]),
      len_le := hc.len_le, len_lt := hc.len_lt, z_mod := hc.z_mod }

theorem bufferSize_eq {M z : Nat} (hmod : z % mib = 0) (hlo : z ≤ M + 64 + mib)
    (hhi : M + 64 < z) : z = bufferSize M := by
  have hmod' : z % 1048576 = 0 := hmod
  have hlo' : z ≤ M + 64 + 1048576 := hlo
  unfold bufferSize
  omega

/-- At `.Lexe_parse` with the whole input read. -/
theorem atParse_of_common {inputs : ProcessInputs} {sp0 : BitVec 64} {stk : List (BitVec 8)}
    {rest : SepProp} {z : Nat} {s : State}
    (hc : Common inputs sp0 (tablesMem ∗ ((sp0 - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗ rest)
      inputs.stdin.length z s)
    (hpc : s.pc = ExeLabels.parse) (halign : sp0 &&& 0xf#64 = 0#64)
    (hstk : stk.length = stackOwned)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 inputs.stdin.length)
    (hlo : z ≤ inputs.stdin.length + 64 + mib) (hhi : inputs.stdin.length + 64 < z) :
    AtParse inputs s := by
  have hz := bufferSize_eq hc.z_mod hlo hhi
  subst hz
  have hb : buf inputs inputs.stdin.length (bufferSize inputs.stdin.length) =
      inputs.stdin ++
        List.replicate (bufferSize inputs.stdin.length - inputs.stdin.length) 0#8 := by
    unfold buf; rw [List.take_of_length_le (Nat.le_refl _)]
  have hm := hc.memory
  rw [hb, sepConj_left_comm, sepConj_left_comm (ExeLabels.imageEnd ↦ₛ _)] at hm
  exact
    { pc := hpc, running := hc.running, sp_aligned := by rw [hc.sp]; exact halign,
      size := hc.len_lt, x19 := hc.x19, x20 := hx20, x22 := hc.x22, brk := hc.brk,
      brkStart := hc.brkStart, physMem := hc.physMem, trace := hc.trace, code := hc.code,
      memory := ⟨stk, rest, hstk, by rw [hc.sp]; exact hm⟩, heap := hc.heap }

theorem read_step {inputs : ProcessInputs} {sp0 : BitVec 64} {R : SepProp} {len z : Nat}
    {s : State} (h : AtRead inputs sp0 R len z s)
    (hparse : len = inputs.stdin.length → ∀ s', Common inputs sp0 R inputs.stdin.length z s' → s'.pc = ExeLabels.parse →
      s'.readReg64 .x20 = BitVec.ofNat 64 inputs.stdin.length → AtParse inputs s') :
    Goal inputs s ∨ ∃ len' s', Steps exeProgram s s' ∧ len < len' ∧
      (AtRead inputs sp0 R len' z s' ∨ AtGrow inputs sp0 R len' z s') := by
  obtain ⟨s2, r, hst, hpc2, hrun2, hx0, hx20, hx22, hr_le, hlr, hr0, htr2, hL2, ⟨P, hmP⟩,
    hcom⟩ := read_mid h
  have hlo := h.lo
  have hhi := h.hi
  have hlt := h.len_lt
  have hmib : mib = 1048576 := rfl
  by_cases hr : r = 0
  · subst hr
    have hM := hr0 rfl
    have hc := hcom (by omega)
    rw [Nat.add_zero] at hc
    obtain ⟨s3, hst3, hpc3, hrun3, Pf, hm3, hpost⟩ :=
      run_block (after_parse_spec s2 _ hpc2 hrun2 hx0) hc.memory hc.code
    obtain ⟨rfl, hk, h19, h20, h22⟩ := hpost
    have hc3 := common_transfer hc hk hrun3 hst3 h19 h22
    rw [hM] at hc3
    refine Or.inl (Or.inr ⟨s3, hst.trans hst3, hparse hM s3 hc3 hpc3 ?_⟩)
    rw [h20, hx20, hM]
  · have hrpos : 0 < r := by omega
    by_cases hbig : 2 ^ 31 ≤ len + r
    · obtain ⟨s3, hst3, hpc3, hrun3, Pf, hm3, hpost⟩ := run_block
        (after_large_spec s2 P r len hpc2 hrun2 hx0 hx20 hrpos (by omega) hbig (by omega)) hmP hL2
      obtain ⟨rfl, ⟨hmem3, hfs3, hbrk3, hbs3, hph3, htr3, hsp3⟩, hx0', hx8'⟩ := hpost
      exact Or.inl (goal_of_steps (hst.trans hst3) (Or.inl (exit_finishes hpc3 hrun3 hx0' hx8'
        (htr3.trans htr2) (hst3.codeLoaded hL2) (by omega))))
    · have hc := hcom (by omega)
      right
      by_cases hfull : z ≤ len + r + 64
      · obtain ⟨s3, hst3, hpc3, hrun3, Pf, hm3, hpost⟩ := run_block
          (after_grow_spec s2 _ r len z hpc2 hrun2 hx0 hx20 hx22 hrpos (by omega) (by omega)
            hfull (by omega)) hc.memory hc.code
        obtain ⟨rfl, hk, h19, h20, h22⟩ := hpost
        exact ⟨len + r, s3, hst.trans hst3, by omega, Or.inr
          { toCommon := common_transfer hc hk hrun3 hst3 h19 h22, pc := hpc3, x20 := h20,
            full := Or.inl (by omega) }⟩
      · obtain ⟨s3, hst3, hpc3, hrun3, Pf, hm3, hpost⟩ := run_block
          (after_read_spec s2 _ r len z hpc2 hrun2 hx0 hx20 hx22 hrpos (by omega) (by omega)
            (by omega) (by omega)) hc.memory hc.code
        obtain ⟨rfl, hk, h19, h20, h22⟩ := hpost
        exact ⟨len + r, s3, hst.trans hst3, by omega, Or.inl
          { toCommon := common_transfer hc hk hrun3 hst3 h19 h22, pc := hpc3, x20 := h20,
            lo := by omega, hi := by omega }⟩

end SimdJson.Exe.ReadPhase
