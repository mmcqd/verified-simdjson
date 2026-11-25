import SimdJson.Exe.ReadPhase.Steps1

/-!
# Read phase: one grow

From `.Lexe_grow` with `len` bytes in a `z`-byte buffer: the system has 1 MiB more for the
buffer, and the program is at `.Lexe_read` with a `z + C`-byte buffer; or it has not, the
`brk` stops the process out of memory, and less than `memoryNeeded` was available. (The
`.Lexe_no_memory` branch is not taken: the heap above the break is free.)
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 Arm64.Process ProofLib SimdJson.Generated

set_option linter.literalFetch false

/-- The buffer never exceeds what `memoryNeeded` allows for. -/
theorem grow_bound {len z M : Nat} (hfull : len + 64 = z ∨ (len = 0 ∧ z = 0)) (hle : len ≤ M)
    (hlt : len < 2 ^ 31) (hmod : z % mib = 0) : z + mib ≤ memoryNeeded M := by
  have hmib : mib = 1048576 := rfl
  have hmod' : z % 1048576 = 0 := hmod
  unfold memoryNeeded inputLimit
  split <;> omega

theorem phys_arith {b c d z m P : Nat} (h1 : b = c - m) (h2 : c = d) (hp : m ≤ d)
    (h3 : d + z = P) : b + (z + m) = P := by omega

theorem grow_step {inputs : ProcessInputs} {sp0 : BitVec 64} {R : SepProp} {len z : Nat}
    {s : State} (h : AtGrow inputs sp0 R len z s) :
    Finishes inputs s ∨ ∃ s', Steps exeProgram s s' ∧ AtRead inputs sp0 R len (z + mib) s' := by
  have hmib : mib = 1048576 := rfl
  have hzb : z ≤ 2 ^ 31 + 64 := by have := h.len_lt; rcases h.full with h1 | ⟨_, h1⟩ <;> omega
  obtain ⟨s1, hst1, hpc1, hrun1, Pf1, hm1, hpost1⟩ :=
    run_block (grow1_spec s (ExeLabels.imageEnd ↦ₛ buf inputs len z) h.pc h.running)
      h.memory h.code
  obtain ⟨rfl, ⟨hmem1, hfs1, hbrk1, hbs1, hph1, htr1, hsp1⟩, h0, h9, h8, h30, h19, h20, h22⟩ :=
    hpost1
  have hL1 := hst1.codeLoaded h.code
  have hnb : s.readReg64 .x19 + (s.readReg64 .x22 + 0x100000#64) =
      ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib) := by
    rw [h.x19, h.x22, BitVec.ofNat_add]
  rw [hnb] at h0 h9
  have hmodz : z % 1048576 = 0 := h.z_mod
  have hBz : (ExeLabels.imageEnd + BitVec.ofNat 64 z).toNat = 0x40e000 + z :=
    toNat_imageEnd_add (by omega)
  have hbrkn : s1.brk.toNat = 0x40e000 + z := by rw [hbrk1, h.brk]; exact hBz
  have hnewn : (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat = 0x40e000 + (z + mib) :=
    toNat_imageEnd_add (n := z + mib) (by omega)
  have hu : UnmappedBetween (0x40e000 + z) (2 ^ 38) s1.mem := fun a ha hb =>
    (congrArg (fun m => Memory.perm m a) hmem1).trans (h.heap a (by omega) hb)
  have hgap : BRK_GUARD_GAP = 2 ^ 20 := rfl
  have hmap : s1.mem.canMap s1.brk
      ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat - s1.brk.toNat + BRK_GUARD_GAP) =
        true :=
    hu.canMap (by omega) (by omega) (by omega)
  have hdiff : (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat - s1.brk.toNat = mib := by
    omega
  have hbs : s1.brkStart.toNat = 0x40e000 := by rw [hbs1, h.brkStart]; rfl
  by_cases hp : mib ≤ s1.physMemAvail
  · right
    have hne : ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib) ≠ 0#64 := by
      intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    obtain ⟨s2, hst2, hpc2, hrun2, Pf2, hm2, hpost2⟩ := run_block
      (grow2_spec s1 _ _ hpc1 hrun1 h8 h0 h9 h30 hne (by omega) (by omega)
        (by omega) (by omega) (by omega) hmap (by omega)) hm1 hL1
    obtain ⟨rfl, hmem2, hfs2, hbrk2, hbs2, hph2, htr2, hsp2, h19', h20', h22'⟩ := hpost2
    rw [hdiff] at hm2 hmem2 hph2
    have hlenb : (buf inputs len z).length = z := by
      have := h.len_le
      simp only [buf, List.length_append, List.length_take, List.length_replicate]
      rcases h.full with h1 | ⟨h1, h2⟩ <;> omega
    have hbuf : buf inputs len (z + mib) = buf inputs len z ++ List.replicate mib 0#8 := by
      unfold buf
      rw [List.append_assoc, ← List.replicate_add]
      have e : z + mib - len = z - len + mib := by rcases h.full with h1 | ⟨h1, h2⟩ <;> omega
      rw [e]
    have hmod2 : (z + mib) % mib = 0 := by
      show (z + 1048576) % 1048576 = 0; omega
    refine ⟨s2, hst1.trans hst2,
      { running := hrun2, sp := by rw [hsp2, hsp1, h.sp],
        brkStart := by rw [hbs2, hbs1, h.brkStart],
        trace := by rw [htr2, htr1, h.trace], code := (hst1.trans hst2).codeLoaded h.code,
        stdin := by rw [hfs2, hfs1, h.stdin], fd0 := by rw [hfs2, hfs1, h.fd0],
        x19 := by rw [h19', h19, h.x19], x20 := by rw [h20', h20, h.x20],
        x22 := ?_, brk := hbrk2, physMem := ?_, memory := ?_, heap := ?_,
        len_le := h.len_le, len_lt := h.len_lt, z_mod := hmod2, pc := hpc2,
        lo := by rcases h.full with h1 | ⟨h1, h2⟩ <;> omega,
        hi := by rcases h.full with h1 | ⟨h1, h2⟩ <;> omega }⟩
    · exact h22'.trans (h22.trans ((congrArg (· + 0x100000#64) h.x22).trans
        (BitVec.ofNat_add z mib).symm))
    · rw [hph1] at hp
      exact phys_arith hph2 hph1 hp h.physMem
    · have e : (ExeLabels.imageEnd ↦ₛ buf inputs len (z + mib)) =
          (ExeLabels.imageEnd ↦ₛ buf inputs len z) ∗ (s1.brk ↦ₛ List.replicate mib 0#8) := by
        rw [hbuf, pointsToBytes_append, hlenb, hbrk1, h.brk]
      rw [e, sepConj_comm (ExeLabels.imageEnd ↦ₛ _)]; exact hm2
    · intro a ha hb
      refine (congrArg (fun m => Memory.perm m a) hmem2).trans ?_
      refine (hu.mapZero_above (base := s1.brk) (len := mib) (by omega) (by omega)) a ?_ hb
      omega
  · left
    have hpa_cur : Arm64.pageAlignUp s1.brk.toNat = s1.brk.toNat :=
      pageAlignUp_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hpa_new : Arm64.pageAlignUp (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat =
        (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat :=
      pageAlignUp_of_dvd (Nat.dvd_of_mod_eq_zero (by omega))
    have hq : ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)) == 0#64 ||
        (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).ult s1.brkStart) = false := by
      have h1 : ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have h2 : (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).ult s1.brkStart = false := by
        simp only [BitVec.ult, hnewn, hbs, decide_eq_false_iff_not]; omega
      rw [h1, h2]; rfl
    have hbv : BitVec.ofNat 64 s1.brk.toNat = s1.brk := by simp
    have hc1 : ¬ ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat ≤ s1.brk.toNat) := by
      omega
    have hc2 : (!decide ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat + BRK_GUARD_GAP ≤
        USER_VA_LIMIT) || !s1.mem.canMap s1.brk
          ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat - s1.brk.toNat +
            BRK_GUARD_GAP)) = false := by
      have h1 : (ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat + BRK_GUARD_GAP ≤
          USER_VA_LIMIT := by have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
      rw [decide_eq_true h1, hmap]; rfl
    have hc3 : (!decide ((ExeLabels.imageEnd + BitVec.ofNat 64 (z + mib)).toNat - s1.brk.toNat ≤
        s1.physMemAvail)) = true := by
      rw [hdiff]; simp; omega
    have hex : exeProgram.evalInst (.system false 0#16) s1 = s1.setStatus .OutOfMemory := by
      rw [rp_svc_brk h8]
      simp only [execBrk, h0, hq, hpa_cur, hpa_new, hbv, hc1, hc2, hc3, Bool.false_eq_true,
        ↓reduceIte]
    have hf := rp_fetch (pc := 0x400164#64) rp_decode_0x164
    refine ⟨_, hst1.trans (step_one hrun1 (hpc1 ▸ hf) hL1), Or.inr ⟨by rw [hex]; simp, ?_⟩⟩
    have := h.physMem
    have hb := grow_bound h.full h.len_le h.len_lt h.z_mod
    rw [hph1] at hp
    omega

end SimdJson.Exe.ReadPhase
