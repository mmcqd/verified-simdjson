import SimdJson.Proofs.Fb.ScanSteps

/-!
# Exact fallback: the scan (`0x2194` to `.Lfb_parsed`) computes `fbParse`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte fbInt fbFrac fbParse isExpChar isSignChar expDigits)

set_option linter.literalFetch false

/-- `fbParse` after the mantissa digits, from the position `j` where they stopped. -/
def fbTail (inp : Input) (j : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) :
    List Nat × Bool × Int :=
  if inp.bytes.size ≤ j then (digs, trunc, fe) else (digs, trunc, fbExpFe inp j fe)

/-- What the scan establishes at `.Lfb_parsed`. -/
def FbParsed (base a : BitVec 64) (s t : State) (r : List Nat × Bool × Int)
    (dg' : List (BitVec 8)) : Prop :=
  Keeps fbScanWs s t ∧ t.pc = base + 0x22e4#64 ∧ t.readReg64 .x21 = a + 1216#64 ∧
  t.readReg64 .x22 = BitVec.ofNat 64 r.1.length ∧
  t.readReg64 .x23 = (if r.2.1 then 1#64 else 0#64) ∧ t.readReg64 .x24 = BitVec.ofInt 64 r.2.2 ∧
  FbDigs dg' r.1 ∧ r.1.length ≤ 768

/-- **The scan**: from `0x2194` (after the prologue) to `.Lfb_parsed`, computing `fbParse`. -/
theorem fb_scan {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a bf tb : BitVec 64) (inp : Input) (p : Nat) (sc : Nat → BitVec 64)
    (dg : List (BitVec 8)) (Q : SepProp) (s : State) (L : Nat)
    (hL1 : L ≤ 10 ^ 15) (hL2 : ∀ x, x < L ↔ x < 10 ^ 15)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64) (hp : p < inp.bytes.size) (hdg : dg.length = 784)
    (hpc : s.pc = base + 0x2194#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h0 : s.readReg64 .x0 = bf) (h1 : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (h9 : s.readReg64 .x9 = BitVec.ofNat 64 p) (h7 : s.readReg64 .x7 = tb)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q (byte inp i).toBitVec)
    (htab : ∀ R : SepProp, SepLoad64 (tb + 13352#64) (R ∗ Q) (BitVec.ofNat 64 L))
    (k : ∀ t dg', FbParsed base a s t (fbParse inp p) dg' →
      SepWP (stage2WordsProgram base) tpc t (((a + 1216#64) ↦ₛ dg') ∗
        (fbSlotCells a (fbSc0 sc (if byte inp p == 0x2d then 1#64 else 0#64)) ∗ Q)) post) :
    SepWP (stage2WordsProgram base) tpc s (((a + 1216#64) ↦ₛ dg) ∗ (fbSlotCells a sc ∗ Q)) post := by
  generalize hQ' : fbSlotCells a (fbSc0 sc (if byte inp p == 0x2d then 1#64 else 0#64)) ∗ Q = Q' at k
  have hld' : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) Q' (byte inp i).toBitVec :=
    fun i hi => hQ' ▸ SepLoad8.right (hld i hi)
  have htab' : ∀ R : SepProp, SepLoad64 (tb + 13352#64) (R ∗ Q') (BitVec.ofNat 64 L) := by
    intro R; rw [← hQ', ← sepConj_assoc]; exact htab _
  refine fb_scan_init base s a bf inp p sc _ Q hpc hrun hsp halign h0 h9
    (SepLoad8.right (SepLoad8.right (hld p hp))) ?_
  intro t1 hpc1 hk1 h19 h21 h22 h23 h24
  rw [hQ']
  generalize hd0 : (if byte inp p == 0x2d then p + 1 else p) = d0 at h19
  have hd0le : d0 ≤ inp.bytes.size := by
    rw [← hd0]; split <;> omega
  refine fb_int_loop base a bf inp Q' s hnw h1 hld' (inp.bytes.size - d0) d0 [] false 0 dg t1
    (by omega) hpc1 hk1 h19 h21 (by simpa using h22) (by simpa using h23) (by simpa using h24)
    (fbDigs_nil dg hdg) (by simp) ?_
  intro t2 dg2 hout
  generalize hr : fbInt inp (inp.bytes.size - d0) d0 [] false 0 = r at hout
  obtain ⟨i, digs, trunc, fe⟩ := r
  obtain ⟨hk2, h19b, h21b, h22b, h23b, h24b, hdg2, hlen2, hile, hexit⟩ := hout
  rcases hexit with ⟨hend, hpc2⟩ | ⟨hilt, hnd, hpc2, h10b⟩
  · have hP : fbParse inp p = (digs, trunc, fe) := by
      simp only [fbParse]; rw [hd0, hr]; simp only []; rw [if_pos (by omega)]
    rw [hP] at k
    exact k t2 dg2 ⟨hk2, hpc2, h21b, h22b, h23b, h24b, hdg2, hlen2⟩
  · have h7s : ∀ t, Keeps fbScanWs s t → t.readReg64 .x7 = tb :=
      fun t ht => (ht.2.2.1 .x7 (by simp)).trans h7
    simp only at hilt hnd h10b h19b
    refine fb_dot base t2 _ (byte inp i) _ hpc2 hk2.1 h10b h19b ?_ ?_
    · intro t3 hb hpc3 hk3 h19c
      have hk3' : Keeps fbScanWs s t3 := Keeps.trans hk2 (Keeps.mono hk3 (by simp))
      refine fb_frac_loop base a bf inp Q' s hnw h1 hld' (inp.bytes.size - (i + 1)) (i + 1) digs
        trunc fe dg2 t3 (by omega) hpc3 hk3' (by rw [h19c, BitVec.add_assoc, fb_ofNat_succ])
        ((hk3.2.2.1 .x21 (by simp)).trans h21b) ((hk3.2.2.1 .x22 (by simp)).trans h22b)
        ((hk3.2.2.1 .x23 (by simp)).trans h23b) ((hk3.2.2.1 .x24 (by simp)).trans h24b)
        hdg2 hlen2 ?_
      intro t4 dg4 hout4
      generalize hr2 : fbFrac inp (inp.bytes.size - (i + 1)) (i + 1) digs trunc fe = r2 at hout4
      obtain ⟨j, digs3, trunc3, fe3⟩ := r2
      obtain ⟨hk4, h19d, h21d, h22d, h23d, h24d, hdg4, hlen4, hjle, hexit4⟩ := hout4
      simp only at h19d h21d h22d h23d h24d hdg4 hlen4 hjle
      have hdot : (byte inp i == 0x2e) = true := by simp [hb]
      rcases hexit4 with ⟨hend4, hpc4⟩ | ⟨hjlt, hnd4, hpc4, h10d⟩
      · have hP : fbParse inp p = (digs3, trunc3, fe3) := by
          simp only [fbParse]; rw [hd0, hr]; simp only []; rw [if_neg (by omega), if_pos hdot, hr2]
          simp only []; rw [if_pos (by omega)]
        rw [hP] at k
        exact k t4 dg4 ⟨hk4, hpc4, h21d, h22d, h23d, h24d, hdg4, hlen4⟩
      · refine fb_exp_part base bf tb inp _ Q' s t4 L hL1 hL2 hnw h1 hld' (htab' _) j fe3 hjlt hpc4
          hk4 h10d h19d (h7s t4 hk4) h24d ?_
        intro t5 hk5 hpc5 h24e hregs5
        have hP : fbParse inp p = (digs3, trunc3, fbExpFe inp j fe3) := by
          simp only [fbParse]; rw [hd0, hr]; simp only []; rw [if_neg (by omega), if_pos hdot, hr2]
          simp only []; rw [if_neg (by omega)]
          unfold fbExpFe; split <;> (try split) <;> rfl
        rw [hP] at k
        exact k t5 dg4 ⟨hk5, hpc5, (hregs5 .x21 (by simp)).trans h21d,
          (hregs5 .x22 (by simp)).trans h22d, (hregs5 .x23 (by simp)).trans h23d, h24e, hdg4, hlen4⟩
    · intro t3 hb hpc3 hk3
      have hk3' : Keeps fbScanWs s t3 := Keeps.trans hk2 (Keeps.mono hk3 (by simp))
      have hdot : (byte inp i == 0x2e) = false := by simp [hb]
      refine fb_exp_part base bf tb inp _ Q' s t3 L hL1 hL2 hnw h1 hld' (htab' _) i fe hilt hpc3
        hk3' ((hk3.2.2.1 .x10 (by simp)).trans h10b) ((hk3.2.2.1 .x19 (by simp)).trans h19b)
        (h7s t3 hk3') ((hk3.2.2.1 .x24 (by simp)).trans h24b) ?_
      intro t5 hk5 hpc5 h24e hregs5
      have hP : fbParse inp p = (digs, trunc, fbExpFe inp i fe) := by
        simp only [fbParse]; rw [hd0, hr]; simp only []; rw [if_neg (by omega), hdot]
        simp only [Bool.false_eq_true, ite_false]; rw [if_neg (by omega)]
        unfold fbExpFe; split <;> (try split) <;> rfl
      rw [hP] at k
      exact k t5 dg2 ⟨hk5, hpc5, (hregs5 .x21 (by simp)).trans ((hk3.2.2.1 .x21 (by simp)).trans h21b),
        (hregs5 .x22 (by simp)).trans ((hk3.2.2.1 .x22 (by simp)).trans h22b),
        (hregs5 .x23 (by simp)).trans ((hk3.2.2.1 .x23 (by simp)).trans h23b), h24e, hdg2, hlen2⟩

end SimdJson.Stage2
