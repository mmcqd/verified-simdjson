import SimdJson.Exe.ParsePhase.Finish
import SimdJson.Exe.ParsePhase.Layout
import SimdJson.Exe.ParsePhase.WriteAll

/-!
# Parse phase: allocating the work area

From `.Lexe_parse` to the return of `bl .Lexe_brk` (at `0x98`): the work area of `workPages n`
zero bytes at `x21 = x19 + x22`, or out of memory, in which case `memoryNeeded` was not
available.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated

set_option linter.literalFetch false

theorem pp_canMap {s : State} {start : BitVec 64} (heap : HeapFree s start) (k : Nat)
    (h : start.toNat + k ≤ 2 ^ 38) : s.mem.canMap start k = true := by
  unfold Memory.canMap
  rw [Memory.allPerm_iff]
  intro i hi
  have hv : (start + BitVec.ofNat 64 i).toNat = start.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [heap _ (by omega) (by omega)]
  rfl

/-- Drop the precondition to get the out-of-memory assertion. -/
theorem pp_oom_sat {m : Memory} {P R : SepProp} {φ : Prop} (hφ : φ) (h : m ⊨ P ∗ R) :
    m ⊨ ⌜φ⌝ ∗ R := by
  have h' : m ⊨ ⌜φ⌝ ∗ (P ∗ R) := (satisfies_pure_sepConj φ (P ∗ R) m).mpr ⟨hφ, h⟩
  exact Satisfies.drop_mid h'

/-- A `brk` that the memory budget refuses: the run stops out of memory. -/
theorem pp_step_brk_oom {target : BitVec 64} {u : State} {P : SepProp}
    {post : State → SepProp → Prop} {φ : Prop}
    (hpc : u.pc = 0x400164#64) (hrun : u.status = .Running)
    (hx8 : u.readReg64 .x8 = 214#64)
    (hexec : execBrk u = u.setStatus .OutOfMemory) (hφ : φ) :
    SepWP exeProgram target u P post (fun _ => ⌜φ⌝) := by
  have hf := pp_fetch (pc := 0x400164#64) pp_decode_0x164
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (by rw [hpc]; exact hf)
  rw [pp_svc_brk hx8, hexec]
  exact reaches_pc_oom rfl (pp_oom_sat hφ hm)

/-- The work area's address: just after the input buffer. -/
abbrev workBase (n : Nat) : BitVec 64 := ExeLabels.imageEnd + BitVec.ofNat 64 (bufferSize n)

theorem pp_bufferSize_bounds (n : Nat) (hn : n < 2 ^ 31) :
    n + 64 < bufferSize n ∧ bufferSize n ≤ 2 ^ 31 + 2 ^ 20 ∧ bufferSize n % 4096 = 0 := by
  unfold bufferSize; omega

theorem pp_workPages_bounds (n : Nat) (hn : n < 2 ^ 31) :
    workBytes n ≤ workPages n ∧ workPages n < 2 ^ 36 ∧ workPages n % 4096 = 0 ∧ 0 < workPages n := by
  unfold workPages workBytes; omega

theorem pp_workBase_toNat (n : Nat) (hn : n < 2 ^ 31) :
    (workBase n).toNat = 0x40e000 + bufferSize n := by
  have := pp_bufferSize_bounds n hn
  have h1 : (BitVec.ofNat 64 (bufferSize n)).toNat = bufferSize n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : ExeLabels.imageEnd.toNat = 0x40e000 := rfl
  unfold workBase
  rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]

/-- **`.Lexe_brk`** with `x0` a page-aligned break `W` bytes above the current one: either the
    memory is granted (and the routine returns to `x30` with the `W` zero bytes) or the run stops
    out of memory, which only happens when `W` exceeds the budget. -/
theorem pp_brk_sub {target : BitVec 64} (u : State) (P : SepProp) (Q : State → SepProp → Prop)
    (φ : Prop) (NB : BitVec 64) (W : Nat)
    (hpc : u.pc = 0x40015c#64) (hrun : u.status = .Running) (hx0 : u.readReg64 .x0 = NB)
    (hbrk : u.brk.toNat % 4096 = 0) (hNB : NB.toNat = u.brk.toNat + W) (hW : W % 4096 = 0)
    (hW0 : 0 < W) (hbrkS : u.brkStart.toNat ≤ u.brk.toNat)
    (hfit : NB.toNat + 2 ^ 20 ≤ 2 ^ 48)
    (hmap : u.mem.canMap u.brk (W + BRK_GUARD_GAP) = true)
    (hoom : ¬ W ≤ u.physMemAvail → φ)
    (hk : ∀ t : State, t.pc = u.readReg64 .x30 → t.status = .Running →
      (∀ r : Reg, r ∉ [Reg.x0, Reg.x8, Reg.x9, Reg.x30] → t.readReg64 r = u.readReg64 r) →
      t.sp = u.sp → t.trace = u.trace →
      SepWP exeProgram target t ((u.brk ↦ₛ List.replicate W 0#8) ∗ P) Q (fun _ => ⌜φ⌝)) :
    SepWP exeProgram target u P Q (fun _ => ⌜φ⌝) := by
  have hf12 := pp_fetch (pc := 0x40015c#64) pp_decode_0x15c
  have hf13 := pp_fetch (pc := 0x400160#64) pp_decode_0x160
  have hf14 := pp_fetch (pc := 0x400164#64) pp_decode_0x164
  have hf15 := pp_fetch (pc := 0x400168#64) pp_decode_0x168
  have hf16 := pp_fetch (pc := 0x40016c#64) pp_decode_0x16c
  have hf17 := pp_fetch (pc := 0x400170#64) pp_decode_0x170
  wp_step
  try simp only [show LogicalOp.ofBits (1#2) false = LogicalOp.ORR from rfl]
  wp_step
  generalize hv : (((u.writeReg64 (Reg.gpr 9#5) NB).writeReg64 (Reg.gpr 8#5) 214#64).setPC
    0x400164#64) = v
  have vpc : v.pc = 0x400164#64 := by subst hv; simp
  have vrun : v.status = .Running := by subst hv; simp [hrun]
  have vx8 : v.readReg64 .x8 = 214#64 := by subst hv; simp
  have vx0 : v.readReg64 .x0 = NB := by subst hv; simp [hx0]
  have vx9 : v.readReg64 .x9 = NB := by subst hv; simp
  have vbrk : v.brk = u.brk := by subst hv; simp
  have vbrkS : v.brkStart = u.brkStart := by subst hv; simp
  have vphys : v.physMemAvail = u.physMemAvail := by subst hv; simp
  have vmem : v.mem = u.mem := by subst hv; simp
  have vsp : v.sp = u.sp := by subst hv; simp
  have vtr : v.trace = u.trace := by subst hv; simp
  have vreg : ∀ r : Reg, r ≠ .x8 → r ≠ .x9 → v.readReg64 r = u.readReg64 r := by
    intro r h8 h9; subst hv
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h8,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9]
  clear hv
  have hne : NB ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hNB] at this; simp at this; omega
  have hpa1 : Arm64.pageAlignUp v.brk.toNat = v.brk.toNat :=
    pageAlignUp_of_dvd (Nat.dvd_of_mod_eq_zero (by rw [vbrk]; exact hbrk))
  have hpa2 : Arm64.pageAlignUp (v.readReg64 .x0).toNat = (v.readReg64 .x0).toNat :=
    pageAlignUp_of_dvd (Nat.dvd_of_mod_eq_zero (by rw [vx0, hNB]; omega))
  have e1 : NB.toNat - v.brk.toNat = W := by rw [hNB, vbrk]; omega
  by_cases hfitp : W ≤ u.physMemAvail
  · refine SepWP.step_svc_brk_grow_bytes (newBrk := NB)
      vpc vrun hf14 vx8 vx0 hne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pp_svc_brk vx8)
    · rw [vbrkS, vbrk]; exact hbrkS
    · rw [vbrk, hNB]; omega
    · unfold BRK_GUARD_GAP PAGE_SIZE; omega
    · rw [vbrk]; exact hbrk
    · rw [hNB]; omega
    · rw [e1, vmem, vbrk]; exact hmap
    · rw [e1, vphys]; exact hfitp
    intro m' s'
    rw [e1, vbrk]
    have tpc : s'.pc = 0x400168#64 := by simp [s']
    have trun : s'.status = .Running := by simp [s', vrun]
    have tx0 : s'.readReg64 .x0 = NB := by simp [s']
    have treg : ∀ r : Reg, r ≠ .x0 → s'.readReg64 r = v.readReg64 r := by
      intro r hr; simp [s', Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr]
    have tsp : s'.sp = u.sp := by simp [s', vsp]
    have ttr : s'.trace = u.trace := by simp [s', vtr]
    have tx9 : s'.readReg64 .x9 = NB := by rw [treg _ (by decide), vx9]
    have tx30 : s'.readReg64 .x30 = u.readReg64 .x30 := by
      rw [treg _ (by decide), vreg _ (by decide) (by decide)]
    have treg' : ∀ r : Reg, r ∉ [Reg.x0, Reg.x8, Reg.x9, Reg.x30] →
        s'.readReg64 r = u.readReg64 r := by
      intro r hr
      obtain ⟨h0, h8, h9, _⟩ := pp_not_mem4 hr
      rw [treg _ h0, vreg _ h8 h9]
    clear_value s'
    sym_block 3
    refine hk _ (by simp [tx30]) (by simp [trun]) ?_ (by simp [tsp]) (by simp [ttr])
    intro r hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState]
    exact treg' r hr
  · refine pp_step_brk_oom vpc vrun vx8 ?_ (hoom hfitp)
    refine execBrk_oom v (by rw [vx0]; exact hne) ?_ ?_ ?_ ?_ ?_
    · simp only [BitVec.ule, decide_eq_true_eq, vx0, vbrkS, hNB]; omega
    · rw [hpa1, hpa2, vx0, hNB, vbrk]; omega
    · rw [hpa2, vx0]; unfold BRK_GUARD_GAP PAGE_SIZE USER_VA_LIMIT; omega
    · rw [hpa1, hpa2, vx0, BitVec.ofNat_toNat, BitVec.setWidth_eq, vmem, vbrk]
      rw [show NB.toNat - u.brk.toNat = W by omega]; exact hmap
    · rw [hpa1, hpa2, vx0, vbrk, vphys]; omega

/-- **The allocation**: from `.Lexe_parse` to the return of `bl .Lexe_brk`, gaining the
    zero-filled work area; or out of memory, with less than `memoryNeeded` available. -/
theorem pp_alloc (inputs : ProcessInputs) (s : State) (P : SepProp) (Q : State → SepProp → Prop)
    (n : Nat) (hn : n < 2 ^ 31) (hlen : inputs.stdin.length = n)
    (hpc : s.pc = ExeLabels.parse) (hrun : s.status = .Running)
    (hx19 : s.readReg64 .x19 = ExeLabels.imageEnd) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (hx22 : s.readReg64 .x22 = BitVec.ofNat 64 (bufferSize n))
    (hbrk : s.brk = workBase n) (hbrkS : s.brkStart = ExeLabels.imageEnd)
    (hphys : s.physMemAvail + bufferSize n = inputs.physMemAvail)
    (heap : HeapFree s (workBase n))
    (hk : ∀ t : State, t.pc = 0x400098#64 → t.status = .Running →
      t.readReg64 .x19 = ExeLabels.imageEnd → t.readReg64 .x20 = BitVec.ofNat 64 n →
      t.readReg64 .x21 = workBase n → t.readReg64 .x22 = BitVec.ofNat 64 (bufferSize n) →
      t.readReg64 .x28 = BitVec.ofNat 64 (n / 64) → t.sp = s.sp → t.trace = s.trace →
      SepWP exeProgram exitSvc t ((workBase n ↦ₛ List.replicate (workPages n) 0#8) ∗ P) Q
        (oomP inputs)) :
    SepWP exeProgram exitSvc s P Q (oomP inputs) := by
  have hb := pp_bufferSize_bounds n hn
  have hw := pp_workPages_bounds n hn
  have hwb := pp_workBase_toNat n hn
  have hf0 := pp_fetch (pc := 0x400068#64) pp_decode_0x68
  have hf1 := pp_fetch (pc := 0x40006c#64) pp_decode_0x6c
  have hf2 := pp_fetch (pc := 0x400070#64) pp_decode_0x70
  have hf3 := pp_fetch (pc := 0x400074#64) pp_decode_0x74
  have hf4 := pp_fetch (pc := 0x400078#64) pp_decode_0x78
  have hf5 := pp_fetch (pc := 0x40007c#64) pp_decode_0x7c
  have hf6 := pp_fetch (pc := 0x400080#64) pp_decode_0x80
  have hf7 := pp_fetch (pc := 0x400084#64) pp_decode_0x84
  have hf8 := pp_fetch (pc := 0x400088#64) pp_decode_0x88
  have hf9 := pp_fetch (pc := 0x40008c#64) pp_decode_0x8c
  have hf10 := pp_fetch (pc := 0x400090#64) pp_decode_0x90
  have hf11 := pp_fetch (pc := 0x400094#64) pp_decode_0x94
  have hf12 := pp_fetch (pc := 0x40015c#64) pp_decode_0x15c
  have hf13 := pp_fetch (pc := 0x400160#64) pp_decode_0x160
  have hf14 := pp_fetch (pc := 0x400164#64) pp_decode_0x164
  have hf15 := pp_fetch (pc := 0x400168#64) pp_decode_0x168
  have hf16 := pp_fetch (pc := 0x40016c#64) pp_decode_0x16c
  have hf17 := pp_fetch (pc := 0x400170#64) pp_decode_0x170
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine pp_step_bl (by simp) (by simp [hrun]) hf11 ?_
  rw [pp_pages_bv n hn, pp_lsr6 n hn]
  have hNB : (workBase n + BitVec.ofNat 64 (workPages n)).toNat =
      0x40e000 + bufferSize n + workPages n := by
    rw [BitVec.toNat_add, hwb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine pp_brk_sub _ P Q _ (workBase n + BitVec.ofNat 64 (workPages n)) (workPages n)
    (by simp) (by simp [hrun]) (by simp) ?_ ?_ hw.2.2.1 hw.2.2.2 ?_ ?_ ?_ ?_ ?_
  · simp [hbrk, hwb]; omega
  · simp [hbrk, hwb, hNB]
  · simp [hbrk, hbrkS, hwb]
  · rw [hNB]; omega
  · simp only [State.brk_setPC, State.brk_writeReg64, hbrk]
    simp only [State.mem_setPC, State.mem_writeReg64]
    exact pp_canMap heap _ (by rw [hwb]; unfold BRK_GUARD_GAP PAGE_SIZE; omega)
  · intro hno
    simp only [State.physMemAvail_setPC, State.physMemAvail_writeReg64] at hno
    have := pp_oom_bound n hn
    rw [hlen]; omega
  · intro t tpc trun treg tsp ttr
    simp only [State.brk_setPC, State.brk_writeReg64, hbrk]
    have g : ∀ r : Reg, r ∉ [Reg.x0, Reg.x8, Reg.x9, Reg.x30] → r ≠ .x21 → r ≠ .x28 →
        t.readReg64 r = s.readReg64 r := by
      intro r hr h21 h28
      obtain ⟨h0, h8, h9, h30⟩ := pp_not_mem4 hr
      rw [treg r hr]
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h0,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h21, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h28]
    refine hk t (by rw [tpc]; simp) trun ?_ ?_ ?_ ?_ ?_ (by rw [tsp]; simp) (by rw [ttr]; simp)
    · rw [g _ (by simp) (by decide) (by decide), hx19]
    · rw [g _ (by simp) (by decide) (by decide), hx20]
    · rw [treg _ (by simp)]; simp
    · rw [g _ (by simp) (by decide) (by decide), hx22]
    · rw [treg _ (by simp)]; simp

end SimdJson.Exe.ParsePhase
