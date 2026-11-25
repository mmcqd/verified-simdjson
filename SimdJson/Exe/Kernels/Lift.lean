import ProofLib.SepLogic.WP.StepsProcess

/-!
# Moving a kernel's `SepWP` theorem into a larger program

A kernel theorem of the form "for every ghost `i` and entry state `s` with `pre i s`,
`SepWP (pureWordsProg addr words) lr s (A i s) (Q i s)`" holds for any hook-free program `P`
that contains `words` at `addr`, with `ProcessFieldsPreserved` added to the postcondition,
provided the words make no system call. The route: restate it as `subroutine_ok` for
`kSpec pre A Q`, lift with `subroutine_ok_lift_pureWords_process`, and unfold back.
-/

namespace SimdJson.Exe.Kernels

open Arm64 Arm64.Process ProofLib

/-- The `Spec` of a `SepWP`-style kernel theorem: the entry facts as a pure precondition, and
    the final memory as an existential frame `Pf` satisfying `Q`. -/
def kSpec {ι : Type} (pre : ι → State → Prop) (A : ι → State → SepProp)
    (Q : ι → State → State → SepProp → Prop) : Spec ι where
  pre i s := ⌜pre i s⌝ ∗ A i s
  post i s0 sf := ∃∗ Pf, ⌜Q i s0 sf Pf⌝ ∗ Pf

theorem subroutine_ok_kSpec {ι : Type} {addr : BitVec 64} {words : List (BitVec 32)}
    {pre : ι → State → Prop} {A : ι → State → SepProp}
    {Q : ι → State → State → SepProp → Prop}
    (hwp : ∀ i s, pre i s →
      SepWP (pureWordsProg addr words) (s.readReg64 .x30) s (A i s) (Q i s))
    (hret : ∀ i s sf Pf, pre i s → Q i s sf Pf → sf.sp = s.sp ∧ CalleeSavedPreserved s sf) :
    subroutine_ok (pureWordsProg addr words) addr (kSpec pre A Q) := by
  rw [subroutine_ok_iff]
  intro i R s0 _ _ hpre _
  rw [reaches_outcome_iff]
  intro hL
  have hpre' : s0.mem ⊨ (⌜pre i s0⌝ ∗ A i s0) ∗ R := hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre'
  obtain ⟨hp, hm⟩ := hpre'
  obtain ⟨sf, hst, hout⟩ := hwp i s0 hp R hm hL
  refine ⟨sf, hst, ?_⟩
  rcases hout with ⟨hpcf, hrunf, Pf, hmf, hq⟩ | ⟨_, hoom⟩
  · obtain ⟨hspf, hcs⟩ := hret i s0 sf Pf hp hq
    refine Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, ?_⟩
    show sf.mem ⊨ (∃∗ Pf, ⌜Q i s0 sf Pf⌝ ∗ Pf) ∗ R
    rw [sepExists_sepConj_left, satisfies_sepExists]
    exact ⟨Pf, by rw [sepConj_assoc, satisfies_pure_sepConj]; exact ⟨hq, hmf⟩⟩
  · exact False.elim (not_satisfies_false_sepConj hoom)

/-- **The lift.** -/
theorem sepWP_lift {ι : Type} {P : Program} {addr : BitVec 64} {words : List (BitVec 32)}
    {pre : ι → State → Prop} {A : ι → State → SepProp}
    {Q : ι → State → State → SepProp → Prop}
    (hwp : ∀ i s, pre i s →
      SepWP (pureWordsProg addr words) (s.readReg64 .x30) s (A i s) (Q i s))
    (hret : ∀ i s sf Pf, pre i s → Q i s sf Pf → sf.sp = s.sp ∧ CalleeSavedPreserved s sf)
    (hentry : ∀ i s, pre i s →
      s.pc = addr ∧ s.status = .Running ∧ s.sp &&& 0xf#64 = 0#64)
    (h_all : (pureWordsProg addr words).allInstrs (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true)
    (h_words : P.hasWords addr words) (h_no_ext : ∀ pc, P.externAt? pc = none)
    (h_ne : words ≠ [])
    (hpre_mem : ∀ i (s : State) (m : Memory), pre i (s.setMem m) = pre i s)
    (hA_mem : ∀ i (s : State) (m : Memory), A i (s.setMem m) = A i s)
    (hQ_mem : ∀ i (s0 sf : State) (m0 mf : Memory),
      Q i (s0.setMem m0) (sf.setMem mf) = Q i s0 sf) :
    ∀ i s, pre i s →
      SepWP P (s.readReg64 .x30) s (A i s)
        (fun sf Pf => Q i s sf Pf ∧ ProcessFieldsPreserved s sf) := by
  have hl := subroutine_ok_lift_pureWords_process (P := P)
    (subroutine_ok_kSpec hwp hret) h_all h_words h_no_ext rfl rfl rfl h_ne
    (fun i s m => by simp only [kSpec, hpre_mem, hA_mem])
    (fun i s0 sf m0 mf => by simp only [kSpec, hQ_mem])
  intro i s hp R hm hL
  obtain ⟨hpc, hrun, hal⟩ := hentry i s hp
  have hspa : s.spAligned = true := by
    unfold State.spAligned; rw [hal]; rfl
  have h1 := (subroutine_ok_iff.1 hl) i R s hpc hrun
    (by
      show s.mem ⊨ (⌜pre i s⌝ ∗ A i s) ∗ R
      rw [sepConj_assoc, satisfies_pure_sepConj]; exact ⟨hp, hm⟩) hspa
  obtain ⟨sf, hst, hout⟩ := reaches_outcome_iff.1 h1 hL
  refine ⟨sf, hst, ?_⟩
  rcases hout with ⟨⟨hpcf, _, hrunf⟩, _, hpost⟩ | ⟨_, hp'⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · refine Or.inl ⟨hpcf, hrunf, ?_⟩
    have hpost' : sf.mem ⊨
        (⌜ProcessFieldsPreserved s sf⌝ ∗ (∃∗ Pf, ⌜Q i s sf Pf⌝ ∗ Pf)) ∗ R := hpost
    rw [sepConj_assoc, satisfies_pure_sepConj] at hpost'
    obtain ⟨hpf, hpost''⟩ := hpost'
    rw [sepExists_sepConj_left, satisfies_sepExists] at hpost''
    obtain ⟨Pf, h⟩ := hpost''
    rw [sepConj_assoc, satisfies_pure_sepConj] at h
    exact ⟨Pf, h.2, h.1, hpf⟩
  · exact False.elim (not_satisfies_false_sepConj hp')
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

end SimdJson.Exe.Kernels
