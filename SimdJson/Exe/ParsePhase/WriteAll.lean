import SimdJson.Exe.ParsePhase.Fetch
import ProofLib.SepLogic.SymBlock.Tactic

/-!
# Parse phase: `.Lexe_write_all`

`write(1, x1, x2)` until all `x2` bytes at `x1` are written. Each `write` transfers
`min count MAX_RW_COUNT` bytes, so the loop runs more than once for outputs of 2 GiB or more.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

set_option linter.literalFetch false

/-- What `.Lexe_write_all` guarantees on return: the bytes were appended to standard output,
    and every register but `x0`, `x1`, `x2`, `x8` (and the flags) is unchanged. -/
def WriteAllPost (s : State) (a : BitVec 64) (bs : List (BitVec 8)) (sf : State) (Pf : SepProp) :
    Prop :=
  (Pf ⊢ a ↦ₛ bs) ∧ sf.trace = s.trace ++ TraceEvent.ofBytes .stdout bs ∧ sf.sp = s.sp ∧
  ∀ r : Reg, r ∉ [Reg.x0, Reg.x1, Reg.x2, Reg.x8] → sf.readReg64 r = s.readReg64 r

/-- Frame `F` (on the left) through a `SepWP` with an arbitrary postcondition. -/
theorem pp_frame_left {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop}
    (h : SepWP prog target_pc s P post) :
    SepWP prog target_pc s (F ∗ P) (fun sf Pf => ∃ P₀, (Pf ⊢ F ∗ P₀) ∧ post sf P₀) := by
  unfold SepWP at h ⊢
  intro R hm
  have hm' : s.mem ⊨ P ∗ (F ∗ R) := by rw [sepConj_comm F P, sepConj_assoc] at hm; exact hm
  refine reaches_pc_mono (h (F ∗ R) hm') ?_ (fun _ _ ho => Satisfies.drop_mid ho)
  intro sf _ _ ⟨P₀, hmf, hp⟩
  exact ⟨F ∗ P₀, by rw [sepConj_comm F P₀, sepConj_assoc]; exact hmf, P₀, Entails.refl _, hp⟩

theorem pp_sle_zero (K : BitVec 64) (h1 : K.toNat < 2 ^ 31) (h2 : 0 < K.toNat) :
    K.sle 0#64 = false := by
  have h1' : K < 0x80000000#64 := by bv_omega
  have h2' : K ≠ 0#64 := by bv_omega
  clear h1 h2
  bv_decide

theorem pp_ofNat_toNat {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem pp_not_mem4 {r a b c d : Reg} (h : r ∉ [a, b, c, d]) : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

/-- **`.Lexe_write_all`**: from its entry with `x1 = a` and `x2 = bs.length > 0`, owning the
    bytes `bs` at `a`, the routine returns to `x30` having appended `bs` to standard output. -/
theorem pp_write_all (L : Nat) : ∀ (bs : List (BitVec 8)) (s : State) (a : BitVec 64),
    bs.length = L →
    s.pc = ExeLabels.write_all → s.status = .Running →
    s.readReg64 .x1 = a → s.readReg64 .x2 = BitVec.ofNat 64 bs.length →
    0 < bs.length → a.toNat + bs.length ≤ 2 ^ 40 →
    SepWP exeProgram (s.readReg64 .x30) s (a ↦ₛ bs) (WriteAllPost s a bs) := by
  induction L using Nat.strongRecOn with
  | _ L ih =>
  intro bs s a hL hpc hrun hx1 hx2 hpos hva
  have hf0 := pp_fetch (pc := 0x400174#64) pp_decode_0x174
  have hf1 := pp_fetch (pc := 0x400178#64) pp_decode_0x178
  have hf2 := pp_fetch (pc := 0x40017c#64) pp_decode_0x17c
  have hf3 := pp_fetch (pc := 0x400180#64) pp_decode_0x180
  have hf4 := pp_fetch (pc := 0x400184#64) pp_decode_0x184
  have hf5 := pp_fetch (pc := 0x400188#64) pp_decode_0x188
  have hf6 := pp_fetch (pc := 0x40018c#64) pp_decode_0x18c
  have hf7 := pp_fetch (pc := 0x400190#64) pp_decode_0x190
  have hf8 := pp_fetch (pc := 0x400194#64) pp_decode_0x194
  have hsvc : ∀ t : State, t.readReg64 .x8 = 64#64 →
      exeProgram.evalInst (.system false 0#16) t = execWrite t := fun t h => pp_svc_write h
  generalize hk : min bs.length MAX_RW_COUNT = k
  have hk0 : 0 < k := by simp [MAX_RW_COUNT] at hk; omega
  have hk1 : k ≤ 0x7ffff000 := by simp [MAX_RW_COUNT] at hk; omega
  have hk2 : k ≤ bs.length := by simp [MAX_RW_COUNT] at hk; omega
  have hsplit : (a ↦ₛ bs) = (a ↦ₛ bs.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ bs.drop k) := by
    conv => lhs; rw [← List.take_append_drop k bs]
    rw [pointsToBytes_append, List.length_take, Nat.min_eq_left (by omega)]
  have htr : ∀ t : State, t.trace = s.trace ++ TraceEvent.ofBytes .stdout (bs.take k) →
      ∀ t' : State, t'.trace = t.trace ++ TraceEvent.ofBytes .stdout (bs.drop k) →
      t'.trace = s.trace ++ TraceEvent.ofBytes .stdout bs := by
    intro t ht t' ht'
    rw [ht', ht, List.append_assoc, TraceEvent.ofBytes, TraceEvent.ofBytes, ← List.map_append,
      List.take_append_drop]
    rfl
  rw [hsplit]
  generalize exeProgram = prog at *
  sym_block 2
  refine SepWP.step_svc_write_stdio_clamped true (pc := 0x40017c#64)
    (count := BitVec.ofNat 64 bs.length) (by simp) (by simp [hrun])
    hf2 (by simp) (by simp [hx1]) (by simp [hx2]) ?_ (hsvc _ (by simp)) ?_ ?_
  · rw [List.length_take]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega), hk]
    generalize hu : (((((s.writeReg64 (Reg.gpr 0#5) 1#64).writeReg64 (Reg.gpr 8#5) 64#64).setPC
      (4194676#64 + 8#64)).setMem m).appendTrace
        (TraceEvent.ofBytes (if true = true then OutputStream.stdout else OutputStream.stderr)
          (List.take k bs))) = u
    have hu1 : u.readReg64 .x1 = a := by subst hu; simp [hx1]
    have hu2 : u.readReg64 .x2 = BitVec.ofNat 64 bs.length := by subst hu; simp [hx2]
    have hur : u.status = .Running := by subst hu; simp [hrun, State.appendTrace]
    have hut : u.trace = s.trace ++ TraceEvent.ofBytes .stdout (bs.take k) := by
      subst hu; simp
    have husp : u.sp = s.sp := by subst hu; simp
    have hureg : ∀ r : Reg, r ∉ [Reg.x0, Reg.x1, Reg.x2, Reg.x8] →
        u.readReg64 r = s.readReg64 r := by
      intro r hr
      obtain ⟨h0, _, _, h8⟩ := pp_not_mem4 hr
      subst hu
      simp only [State.readReg64_appendTrace, Arm64.State.readReg64_setMem,
        Arm64.State.readReg64_setPC]
      rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h8,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h0]
    have hu30 : u.readReg64 .x30 = s.readReg64 .x30 := hureg .x30 (by simp)
    clear hu
    have hsle : (BitVec.ofNat 64 k).sle 0#64 = false := by
      exact pp_sle_zero _ (by rw [pp_ofNat_toNat (by omega)]; omega)
        (by rw [pp_ofNat_toNat (by omega)]; omega)
    by_cases hkL : k = bs.length
    · have heq : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 k := by rw [hkL]
      sym_block
      refine SepWP.done (by simp [hu30]) (by simp [hur]) ⟨?_, ?_, ?_, ?_⟩
      · rw [← hsplit]; exact Entails.refl _
      · simp only [State.trace_setMem, State.trace_setPC, State.trace_setPState,
          State.trace_writeReg64]
        rw [hut, hkL, List.take_length]
      · simp [husp]
      · intro r hr
        obtain ⟨h0, h1, h2, h8⟩ := pp_not_mem4 hr
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ h1,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ h0]
        exact hureg r hr
    · have hne : BitVec.ofNat 64 bs.length ≠ BitVec.ofNat 64 k := by
        intro h
        have := congrArg BitVec.toNat h
        rw [pp_ofNat_toNat (by omega), pp_ofNat_toNat (by omega)] at this
        exact hkL this.symm
      sym_block 5
      generalize ht : (((((((u.writeReg64 Reg.x0 (BitVec.ofNat 64 k)).setPC (4194684#64 + 4#64)).writeReg64
        (Reg.gpr 1#5) (a + BitVec.ofNat 64 k)).writeReg64
          (Reg.gpr 2#5) (BitVec.ofNat 64 bs.length - BitVec.ofNat 64 k)).setPState
            ((evalAddSub RegWidth.W64 AddSubOp.SUBS (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 k)).snd.getD
              ((evalAddSub RegWidth.W64 AddSubOp.SUBS (BitVec.ofNat 64 k) 0#64).snd.getD
                ((u.writeReg64 Reg.x0 (BitVec.ofNat 64 k)).setPC (4194684#64 + 4#64)).pstate))).setPC
        (4194688#64 + 18446744073709551604#64)).setMem m) = t
      have htpc : t.pc = ExeLabels.write_all := by subst ht; simp
      have htrun : t.status = .Running := by subst ht; simp [hur]
      have htx1 : t.readReg64 .x1 = a + BitVec.ofNat 64 k := by subst ht; simp
      have htx2 : t.readReg64 .x2 = BitVec.ofNat 64 (bs.drop k).length := by
        subst ht; simp only [List.length_drop]
        simp
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, pp_ofNat_toNat (by omega), pp_ofNat_toNat (by omega),
          pp_ofNat_toNat (by omega)]
        omega
      have httr : t.trace = u.trace := by subst ht; simp
      have htsp : t.sp = u.sp := by subst ht; simp
      have htreg : ∀ r : Reg, r ∉ [Reg.x0, Reg.x1, Reg.x2, Reg.x8] →
          t.readReg64 r = s.readReg64 r := by
        intro r hr
        obtain ⟨h0, h1, h2, h8⟩ := pp_not_mem4 hr
        subst ht
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ h1,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ h0]
        exact hureg r hr
      have ht30 : t.readReg64 .x30 = s.readReg64 .x30 := htreg .x30 (by simp)
      clear ht
      have hI := ih (bs.length - k) (by omega) (bs.drop k) t (a + BitVec.ofNat 64 k)
        (by simp) htpc htrun htx1 htx2 (by simp; omega)
        (by simp only [List.length_drop]; rw [BitVec.toNat_add, pp_ofNat_toNat (by omega)]; omega)
      rw [ht30] at hI
      refine SepWP.mono (pp_frame_left hI) ?_
      intro sf Pf _ _ ⟨P₀, hent, hP0, htr', hsp', hreg'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsplit]; exact Entails.trans hent (sepConj_mono_right hP0)
      · exact htr u hut sf (htr'.trans (by rw [httr]))
      · simp only [hsp', htsp, husp]
      · intro r hr
        rw [hreg' r hr, htreg r hr]
  · simp only [USER_VA_LIMIT, BitVec.toNat_ofNat]; omega

end SimdJson.Exe.ParsePhase
