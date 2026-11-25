import SimdJson.Proofs.NumRoutines.ElComp
import SimdJson.Proofs.NumRoutines.ElStore
import SimdJson.Proofs.NumRoutines.ElFacts

/-!
# `.Leisel_lemire_fast` meets its contract (`ElRoutineStatement`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords signBit elGeneral
  ElResult elSlow exactFallback)
open SimdJson.Format.Stage2Tables (powerOfFive128)
open SimdJson.Proofs.Stage1Loop (u64Set)

theorem keeps_inv {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hk : ElKeeps s t) : InvExceptPC base c entry cont σ d t := by
  refine inv_keep hcont hinv hk.run hk.sp ?_ hk.vregs
  intro r hr
  apply hk.regs r
  intro h
  apply hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with h | h | h | h | h | h <;> simp [h]

/-- `.Lfail` reached from inside the routine. -/
theorem el_fail_at {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hk : ElKeeps s t) (hpc : t.pc = base + 0x19d4#64) :
    Run base c entry none t (LiveMemory base c entry d) := by
  have hi := keeps_inv hcont hinv hk
  unfold InvExceptPC at hi
  exact fail_exit base c entry d t hpc hk.run (by simpa using hi.sp) hi.sp_aligned
    (by simpa using hi.x18) (fun i h1 h2 => by simpa using hi.vregs i h1 h2) hi.sized

theorem tag_double (b : UInt64) :
    (numberWords (.double b)).1.toBitVec = 0x6400000000000000#64 := rfl

/-- The two stores and the `ret`, then the caller's continuation. -/
theorem el_done {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} {r : Option (Array UInt64 × Array UInt8)} (bits : UInt64)
    (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hcap : σ.tape.size + 1 < c.tapeCap)
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      (some (pushNumber σ (.double bits))))
    (hpc : t.pc = s.readReg64 .x30) (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 3 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i)
    (h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 16#64) :
    SepWP (stage2WordsProgram base) (returnAddress entry) t
      (((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ 0x6400000000000000#64) ∗
        ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ bits.toBitVec) ∗
        LiveTape2Rest base c entry d σ.tape.size (σ.tape.size + 1))
      (FinalPost c entry r) := by
  have ha : c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64 =
      c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have h4' : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2)) := by
    rw [h4, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [ha, ← tag_double bits, show bits.toBitVec = (numberWords (.double bits)).2.toBitVec from rfl,
    live_tape2_join base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hcap]
  exact hret _ t (inv_push (.double bits) hcont hinv hroom hrun hsp hregs hv h4') hpc

theorem slt342 (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (BitVec.ofInt 64 e).slt (-342#64) = decide (e < -342) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, toInt_ofInt_small e h1 h2]
  rw [show (-342#64 : BitVec 64).toInt = -342 from rfl]

theorem slt308 (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (308#64).slt (BitVec.ofInt 64 e) = decide (308 < e) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt, toInt_ofInt_small e h1 h2]
  rfl

/-- The store at `.Lel_zero` (`stp x10, x11`) or after `.Lel_pack` (`stp x10, x14`), from a state
    `t` the routine reached from `s`, when the routine's result is `bits`. -/
theorem el_store_any {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S}
    {d : Data} {s t : State} {r : Option (Array UInt64 × Array UInt8)} (bits : UInt64)
    (site : Bool) (hcont : AfterScalar cont) (hinv : InvExceptPC base c entry cont σ d s)
    (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1) (hcap : σ.tape.size + 1 < c.tapeCap)
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      (some (pushNumber σ (.double bits))))
    (hk : ElKeeps s t)
    (hpc : t.pc = base + (if site then 0x1e0c#64 else 0x1e18#64))
    (hval : t.readReg64 (if site then .x14 else .x11) = bits.toBitVec) :
    Run base c entry r t (LiveMemory base c entry d) := by
  have hi := hinv.x4
  simp only [Arm64.State.readReg64_setPC] at hi
  have h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) :=
    (hk.regs .x4 (by simp)).trans hi
  unfold Run
  rw [live_tape2_split base c entry d σ.tape.size (σ.tape.size + 1) (by omega) hcap]
  have ha : c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) =
      c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [ha]
  have K : ∀ t', t'.pc = t.readReg64 .x30 → t'.status = .Running → t'.sp = t.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x10] → t'.readReg64 r = t.readReg64 r) →
      (∀ i, t'.readVReg128 i = t.readVReg128 i) →
      t'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 16#64 →
      SepWP (stage2WordsProgram base) (returnAddress entry) t'
        (((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ 0x6400000000000000#64) ∗
          ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ bits.toBitVec) ∗
          LiveTape2Rest base c entry d σ.tape.size (σ.tape.size + 1))
        (FinalPost c entry r) := by
    intro t' hpc' hrun' hsp' hregs' hv' h4'
    have h30 : t.readReg64 .x30 = s.readReg64 .x30 := hk.regs .x30 (by simp)
    refine el_done bits hcont hinv hroom hcap hret (hpc'.trans h30) hrun' (hsp'.trans hk.sp) ?_
      (fun i hi => (hv' i).trans (hk.vregs i hi)) h4'
    intro r hr
    have h1 : r ∉ [Reg.x4, .x10] := by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h <;> simp [h]
    have h2 : r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15] := by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h <;> simp [h]
    exact (hregs' r h1).trans (hk.regs r h2)
  cases site
  · exact el_store11 base t _ bits.toBitVec _ _ _ (by simpa using hpc) hk.run h4 (by simpa using hval) K
  · exact el_store14 base t _ bits.toBitVec _ _ _ (by simpa using hpc) hk.run h4 (by simpa using hval) K

theorem el_routine_proof (hFb : FallbackRoutineStatement) : ElRoutineStatement := by
  intro base c entry cont σ d s r p sig e neg hwf hcont hinv hpc hroom hp hx9 hsig hx14 he1 he2
    hx10 hx11 hret
  have hrun : s.status = .Running := by simpa using hinv.running
  have hx7 : s.readReg64 .x7 = c.tables := by simpa using hinv.x7
  have hok := hinv.ok
  have hcap : σ.tape.size + 1 < c.tapeCap := by
    have := hwf.tape_has_room; have := hok.k_le; have := hok.k_pos
    have : σ.k ≤ c.indices.size := hok.k_le
    omega
  have hsb : (if neg then 1#64 else 0#64) <<< 63 = (UInt64.ofNat (signBit neg)).toBitVec :=
    sign_zero neg
  unfold Run
  refine el_seg1 base (LiveMemory base c entry d) s (BitVec.ofNat 64 sig) (BitVec.ofInt 64 e)
    (if neg then 1#64 else 0#64) hpc hrun hx14 hx10 hx11 ?_ ?_ ?_
  · -- zero significand or tiny exponent: `±0.0`
    intro t hpct hk hx11t hcond
    have hel : elSlow (inputOf c.input) p neg sig e = some (UInt64.ofNat (signBit neg)) := by
      unfold elSlow
      by_cases hs0 : sig = 0
      · simp [hs0]
      · rcases hcond with h | h
        · exact absurd (by have := congrArg BitVec.toNat h; simp at this; omega) hs0
        · rw [slt342 e he1 he2] at h
          have h' : e < -342 := by simpa using h
          simp [hs0, elGeneral, h']
    rw [hel] at hret
    exact el_store_any _ false hcont hinv hroom hcap hret hk (by simpa using hpct)
      (by simpa [hsb] using hx11t)
  · -- exponent above 308: infinity, rejected
    intro t hpct hk hs0 hlt hgt
    rw [slt308 e he1 he2] at hgt
    have hgt' : 308 < e := by simpa using hgt
    have hs0' : sig ≠ 0 := by intro h; apply hs0; subst h; rfl
    have hel : elSlow (inputOf c.input) p neg sig e = none := by
      unfold elSlow
      have : ¬ e < -342 := by omega
      simp [hs0', elGeneral, this, hgt']
    rw [hel] at hret
    have hr : r = none := hret
    subst hr
    exact el_fail_at hcont hinv hk hpct
  · intro t hpct hk hx11t hx14t hx10t hs0 hlt hgt
    rw [slt342 e he1 he2] at hlt
    rw [slt308 e he1 he2] at hgt
    have hq1 : -342 ≤ e := by have := hlt; simp at this; omega
    have hq2 : e ≤ 308 := by have := hgt; simp at this; omega
    have hs0' : 0 < sig := by
      rcases Nat.eq_zero_or_pos sig with h | h
      · subst h; exact absurd rfl hs0
      · exact h
    have hx7t : t.readReg64 .x7 = c.tables := (hk.regs .x7 (by simp)).trans hx7
    have hmain := elMain_eq sig e hs0' hsig hq1 hq2
    have hsig0 : (sig == 0) = false := by simp; omega
    refine el_body base (LiveMemory base c entry d) t (BitVec.ofNat 64 sig) (BitVec.ofInt 64 e)
      _ c.tables _ _ hpct hk.run hx14t hx10t hx11t hx7t
      (load_pow5_hi base c entry d e hq1 hq2) (load_pow5_lo base c entry d e hq1 hq2) ?_ ?_ ?_ ?_
    · intro t' hz hpc' hk'
      intro hx11'
      rw [hmain] at hz
      have hel : elSlow (inputOf c.input) p neg sig e = some (UInt64.ofNat (signBit neg)) := by
        unfold elSlow; rw [hsig0]; simp only [Bool.false_eq_true, if_false, hz]
      rw [hel] at hret
      exact el_store_any _ false hcont hinv hroom hcap hret (hk.trans hk') (by simpa using hpc')
        (by simpa [hsb] using hx11')
    · intro t' hz hpc' hk'
      rw [hmain] at hz
      have hel : elSlow (inputOf c.input) p neg sig e = exactFallback (inputOf c.input) p := by
        unfold elSlow; rw [hsig0]; simp only [Bool.false_eq_true, if_false, hz]
      rw [hel] at hret
      have hk2 := hk.trans hk'
      have h30 : t'.readReg64 .x30 = s.readReg64 .x30 := hk2.regs .x30 (by simp)
      have h9 : t'.readReg64 .x9 = BitVec.ofNat 64 p := (hk2.regs .x9 (by simp)).trans hx9
      exact hFb base c entry cont σ d t' r p hwf hcont (keeps_inv hcont hinv hk2) hpc' hroom hp h9
        (by rw [h30]; exact hret)
    · intro t' hz hpc' hk'
      rw [hmain] at hz
      have hel : elSlow (inputOf c.input) p neg sig e = none := by
        unfold elSlow; rw [hsig0]; simp only [Bool.false_eq_true, if_false, hz]
      rw [hel] at hret
      have hr : r = none := hret
      subst hr
      exact el_fail_at hcont hinv (hk.trans hk') hpc'
    · intro t' w hz hpc' hk' hx14'
      rw [hmain] at hz
      have hw := elGeneral_value_lt sig e _ hs0' hsig hq1 hq2 hz
      have hel : elSlow (inputOf c.input) p neg sig e =
          some (UInt64.ofNat (signBit neg + w.toNat)) := by
        unfold elSlow; rw [hsig0]; simp only [Bool.false_eq_true, if_false, hz]
      rw [hel] at hret
      exact el_store_any _ true hcont hinv hroom hcap hret (hk.trans hk') (by simpa using hpc')
        (by simpa [sign_or neg w hw] using hx14')

end SimdJson.Stage2
