import SimdJson.Proofs.NumGeneric.Endings
import SimdJson.Proofs.NumGeneric.ExpLoop

/-!
# `.Lnum_generic`: from `4:` the code computes `genExpPart`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte digitVal expDigits genExpPart genChecks GenScan
  isTerminator isExpChar isSignChar)

theorem ng_mem_genWs {r : Reg} (h : r = .x10 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨
    r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23) : r ∈ ng_genWs := by
  simpa [ng_genWs] using h

/-- `∀ r ∈ ws, r ∈ ng_genWs` for an explicit register list. -/
macro "ng_ws" : term => `((by simp [ng_genWs]))

/-- From `4:` with the byte `byte inp j` (inside the input) in `w10`. -/
theorem ng_exp_part {tpc : BitVec 64} {post : State → SepProp → Prop}
    (inp : Input) (base : BitVec 64) (P : SepProp) (buf tb : BitVec 64) (root : Bool)
    (hnw : buf.toNat + inp.bytes.size < 2 ^ 64) (hsz : inp.bytes.size < 2 ^ 31)
    (hload : ∀ j, j < inp.bytes.size → SepLoad8 (buf + BitVec.ofNat 64 j) P (byte inp j).toBitVec)
    (hterm : ∀ b, b < 256 → SepLoad8 (tb + 256#64 + BitVec.ofNat 64 b) P
      (BitVec.ofNat 8 (Stage2Tables.terminator b)))
    (h14 : SepLoad64 (tb + 13352#64) P (BitVec.ofNat 64 1000000000000000))
    (s : State) (d0 j sig cnt : Nat) (f ovf : Bool) (fe : Int)
    (hpc : s.pc = base + 0x1fd0#64) (hrun : s.status = .Running)
    (h10 : s.readReg64 .x10 = (byte inp j).toBitVec.zeroExtend 64)
    (h19 : s.readReg64 .x19 = buf + BitVec.ofNat 64 j)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size)
    (h7 : s.readReg64 .x7 = tb) (h25 : s.readReg64 .x25 = tb + 256#64)
    (h15 : s.readReg64 .x15 = ngFl f root ovf) (h22 : s.readReg64 .x22 = BitVec.ofInt 64 fe)
    (hj : j < inp.bytes.size) (hfe1 : -2 ^ 32 ≤ fe) (hfe2 : fe ≤ 0)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgKeeps s t →
      genExpPart inp root d0 f sig ovf fe cnt j = .fail →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kchk : ∀ t (isF : Bool) (fe' : Int), t.pc = base + 0x2088#64 →
      NgK [.x10, .x12, .x13, .x14, .x15, .x19, .x22] s t →
      genExpPart inp root d0 f sig ovf fe cnt j = genChecks inp d0 isF sig ovf fe' cnt →
      t.readReg64 .x15 = ngFl isF root ovf → t.readReg64 .x22 = BitVec.ofInt 64 fe' →
      -2 ^ 62 ≤ fe' → fe' ≤ 2 ^ 62 →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hbt : ∀ u : UInt8, u.toNat < 256 := fun u => u.toNat_lt
  refine ng_exp_start_seg base s P buf tb inp.bytes.size j (byte inp j) (byte inp (j + 1)) f root ovf
    hpc hrun h10 h19 h1 h7 h15 hj hnw (fun h => hload (j + 1) h) h14 ?_ ?_ ?_
  · -- no exponent: the terminator check
    intro t hpct hk he
    refine ng_term_seg base t P tb (byte inp j) hpct hk.run ((hk.regs .x25 (by simp)).trans h25)
      ((hk.regs .x10 (by simp)).trans h10) (hterm _ (hbt _)) ?_ ?_
    · intro t' hpc' hk' ht
      refine kfail t' hpc' ((hk.trans hk').toG ng_ws) ?_
      simp [genExpPart, he, ht]
    · intro t' hpc' hk' ht
      refine kchk t' f fe hpc' ((hk.trans hk').mono (by simp)) ?_
        ((hk'.regs .x15 (by simp)).trans ((hk.regs .x15 (by simp)).trans h15))
        ((hk'.regs .x22 (by simp)).trans ((hk.regs .x22 (by simp)).trans h22)) (by omega) (by omega)
      simp [genExpPart, he, ht]
  · intro t hpct hk he hn
    refine kfail t hpct (hk.toG ng_ws) ?_
    simp [genExpPart, he]; omega
  · intro t hpct hk he hn h15' h19' h13' h12' h14' hv4
    have hnn : ¬ inp.bytes.size ≤ j + 1 := by omega
    generalize hes : (if isSignChar (byte inp (j + 1)) = true then j + 2 else j + 1) = es at h19' h13'
    have hes1 : j + 1 ≤ es ∧ es ≤ inp.bytes.size := by
      rw [← hes]; split <;> omega
    have h1t : t.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size := (hk.regs .x1 (by simp)).trans h1
    have h22t : t.readReg64 .x22 = BitVec.ofInt 64 fe := (hk.regs .x22 (by simp)).trans h22
    have h25t : t.readReg64 .x25 = tb + 256#64 := (hk.regs .x25 (by simp)).trans h25
    obtain ⟨hb1, hb2, hb3⟩ := ng_expDigits_inv inp (inp.bytes.size - es) es 0 (by decide)
    generalize hed : expDigits inp (inp.bytes.size - es) es 0 = ed at hb1 hb2 hb3
    obtain ⟨j3, a⟩ := ed
    simp only at hb1 hb2 hb3
    have hgen : ∀ (b : GenScan),
        (if inp.bytes.size ≤ j3 then (if !root || j3 == es then GenScan.fail else b)
          else if j3 == es then .fail else if !isTerminator (byte inp j3) then .fail else b) =
        genExpPart inp root d0 f sig ovf fe cnt j →
        b = genChecks inp d0 true sig ovf
          (if byte inp (j + 1) == 0x2d then fe - a else fe + a) cnt →
        True := fun _ _ _ => trivial
    have hgx : genExpPart inp root d0 f sig ovf fe cnt j =
        (if inp.bytes.size ≤ j3 then (if !root || j3 == es then GenScan.fail else
          genChecks inp d0 true sig ovf (if byte inp (j + 1) == 0x2d then fe - a else fe + a) cnt)
          else if j3 == es then .fail else if !isTerminator (byte inp j3) then .fail else
          genChecks inp d0 true sig ovf (if byte inp (j + 1) == 0x2d then fe - a else fe + a) cnt) := by
      simp only [genExpPart, he, if_true, hnn, if_false, hes, hed]
    clear hgen
    have hfe : -2 ^ 62 ≤ (if byte inp (j + 1) == 0x2d then fe - a else fe + a) ∧
        (if byte inp (j + 1) == 0x2d then fe - a else fe + a) ≤ 2 ^ 62 := by
      split <;> omega
    refine ng_exp_loop inp base P buf hnw hload (inp.bytes.size - es) es 0 t (by omega) (by decide)
      hpct hk.run h19' h1t h12' h14' ?_
    rw [hed]
    intro t2 hk2 hv42 h192 h122 hcase
    simp only at h192 h122 hcase
    have hk12 := hk.trans (hk2.mono (by simp))
    rcases hcase with ⟨hjs, hpc2⟩ | ⟨hjs, hnd, hpc2⟩
    · refine ng_exp_end_seg base t2 P buf j3 es a fe true root ovf (byte inp (j + 1) == 0x2d) hpc2
        hk2.run ((hk2.regs .x15 (by simp)).trans h15') h192 ((hk2.regs .x13 (by simp)).trans h13')
        h122 ((hk2.regs .x22 (by simp)).trans h22t) (hv42.trans hv4) (by omega) (by omega)
        (by omega) ?_ ?_
      · intro t3 hpc3 hk3 hc
        refine kfail t3 hpc3 ((hk12.trans (hk3.mono (by simp))).toG ng_ws) ?_
        rw [hgx]; simp only [show inp.bytes.size ≤ j3 by omega, if_true]
        rcases hc with hc | hc
        · simp [hc]
        · subst hc; simp
      · intro t3 hpc3 hk3 hr hne h223
        refine kchk t3 true _ hpc3 ((hk12.mono (by simp)).trans (hk3.mono (by simp))) ?_
          ((hk3.regs .x15 (by simp)).trans ((hk2.regs .x15 (by simp)).trans h15')) h223 hfe.1 hfe.2
        rw [hgx]; simp [show inp.bytes.size ≤ j3 by omega, hr, hne]
    · have hnle : ¬ inp.bytes.size ≤ j3 := by omega
      refine ng_exp_stop_seg base t2 P buf j3 es a fe (byte inp (j + 1) == 0x2d) (byte inp j3) hpc2
        hk2.run h192 ((hk2.regs .x13 (by simp)).trans h13') h122
        ((hk2.regs .x22 (by simp)).trans h22t) (hv42.trans hv4) (by omega) (by omega) (by omega)
        (hload j3 hjs) ?_ ?_
      · intro t3 hpc3 hk3 hc
        refine kfail t3 hpc3 ((hk12.trans (hk3.mono (by simp))).toG ng_ws) ?_
        rw [hgx]; subst hc; simp [hnle]
      · intro t3 hpc3 hk3 hne h223 h103
        have hk123 := (hk12.toG ng_ws).trans (hk3.toG ng_ws)
        refine ng_term_seg base t3 P tb (byte inp j3) hpc3 hk3.run
          ((hk3.regs .x25 (by simp)).trans ((hk2.regs .x25 (by simp)).trans h25t)) h103
          (hterm _ (hbt _)) ?_ ?_
        · intro t4 hpc4 hk4 ht
          refine kfail t4 hpc4 (hk123.trans (hk4.toG ng_ws)) ?_
          rw [hgx]; simp [hnle, hne, ht]
        · intro t4 hpc4 hk4 ht
          refine kchk t4 true _ hpc4 ((hk12.mono (by simp)).trans ((hk3.mono (by simp)).trans (hk4.mono (by simp)))) ?_
            ((hk4.regs .x15 (by simp)).trans ((hk3.regs .x15 (by simp)).trans
              ((hk2.regs .x15 (by simp)).trans h15')))
            ((hk4.regs .x22 (by simp)).trans h223) hfe.1 hfe.2
          rw [hgx]; simp [hnle, hne, ht]

end SimdJson.Stage2
