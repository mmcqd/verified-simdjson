import SimdJson.Proofs.ObjNum.LongInt

/-!
# Stage 2: numbers in objects (`.Lo_num`)

`obj_number`: the expansion `NUMBER 1, .Lobject_continue, 2, 3, 4` at `.Lo_num`
(`0xd4c`–`0x1500`). The mantissa phase (`NumMant.num_entry_obj`, `NumMant.on_num_long_obj`,
`NumFrac.num_frac_short_obj`, `NumFrac.num_frac_long_obj`) reaches `.Lfail`, `9:`, or one of
the three tails (`on_int_tail`, `on_short_tail`, `on_long_tail`); the tails go on through the
exponent parser (`on_exp`) and the inline conversions (`on_el21`, `on_el22`, `on_el23`) to the
three continuations after the number (`on_fin_comma`, `on_fin_close`, `on_fin_cont`). Together
they compute `fastNumber`, which `fast_number` relates to the model's step.

Pieces (in `ObjNum/`): `Frame` (`on_keep`, `on_inv_cont`, `on_step`), `Pure` (`on_fast`,
`on_emit`), `CloseLimit`, `Fin`, `Comma`, `Push` (`on_stp_push`, `on_clinger_store`), `Bounds`
(copied from `ArrNum/Bounds.lean`), `Goals`, `IntTail`, `ShortTail`, `ElParts`, `ElSites`,
`ExpTail`, `LongTail`, `Gen`, `LongInt`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  fastMant fastScan Mant index_facts)
open SimdJson.Stage2.NumMant (numRd negBit NumKeeps)
open SimdJson.Proofs.NeonSteps (splat8)

/-- `InvExceptPC` through a stretch of the mantissa code. -/
theorem on_nk {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {s s' : State}
    (hinv : InvExceptPC base c entry .objCont σ d s) (hk : NumKeeps s s') :
    InvExceptPC base c entry .objCont σ d s' :=
  on_keep (Or.inr (Or.inl rfl)) hinv hk.1 hk.2.1
    (fun r hr => hk.2.2.1 r (by
      intro h; apply hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h | h <;> simp [h]))
    (fun i hi => hk.2.2.2 i hi)

/-- The constants the mantissa code reads, from `InvExceptPC`. -/
theorem on_consts {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {t : State}
    (h : InvExceptPC base c entry .objCont σ d t) :
    t.readReg64 .x0 = c.buf ∧ t.readReg64 .x7 = c.tables ∧ t.readReg64 .x21 = 100000000#64 ∧
    t.readReg64 .x22 = 10000000000000000#64 ∧ t.readReg64 .x23 = 0x00000001000a0064#64 ∧
    t.readVReg128 16#5 = splat8 0x30#8 ∧ t.readVReg128 17#5 = splat8 10#8 ∧
    t.readVReg128 18#5 = tableVec 13136 ∧ t.readVReg128 19#5 = tableVec 13152 ∧
    t.readVReg128 20#5 = tableVec 13168 ∧ t.readVReg128 21#5 = tableVec 13184 ∧
    t.readVReg128 22#5 = tableVec 13200 ∧ t.readVReg128 23#5 = tableVec 13216 := by
  unfold InvExceptPC at h
  exact ⟨by simpa using h.x0, by simpa using h.x7, by simpa using h.x21, by simpa using h.x22,
    by simpa using h.x23, by simpa using h.v16, by simpa using h.v17, by simpa using h.v18,
    by simpa using h.v19, by simpa using h.v20, by simpa using h.v21, by simpa using h.v22,
    by simpa using h.v23⟩

set_option maxHeartbeats 2000000 in
/-- **Numbers in objects**: `.Lo_num`. -/
theorem obj_number (hSlow : StringSlowStatement) (hEl : ElRoutineStatement)
    (hGen : GenericRoutineStatement) : ObjNumberStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | objValue p => ?_
  | _ => simp [objValueOf] at happ
  simp only [objValueOf, List.mem_cons, List.not_mem_nil, or_false] at happ
  have hok := hinv.ok
  have hn := indices_size_le c
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hroom := hok.tape_room
  simp only [pendingWords] at hroom
  have hpat : (inputOf c.input).idx.getD (σ.k - 1) 0 = p := hok.value_at p (Or.inr rfl)
  have hp : p < c.input.size := by
    rw [← hpat, idx_getD_eq c (by omega)]; exact (index_facts c.input).2 _ _
  have hS : OnSetup base c entry p σ r :=
    ⟨hwf, hp, hk1, hkn, hpat, hroom, on_step (inputOf c.input) p σ happ, hres, hcont⟩
  have hinv0 := on_inv_cont hinv
  have h21 := on_el21 hSlow hEl hS (d := d)
  have h22 := on_el22 hSlow hEl hS (d := d)
  have h23 := on_el23 hSlow hEl hS (d := d)
  have hgen := on_gen hGen hS (d := d)
  have hexp := on_exp hS h21 h22 h23 hgen
  have hpc : s.pc = base + Stage2Labels.o_num := by
    rw [hinv.pc]; simp only [ctlPC, objHandler]
    rw [if_pos (by simpa [classAt] using happ)]
  have hx9 := (hinv.x9 p (Or.inr rfl)).1
  have hx10 := (hinv.x9 p (Or.inr rfl)).2
  have hrun := hinv.running
  obtain ⟨c0, c7, c21, c22, c23, v16, v17, v18, v19, v20, v21, v22, v23⟩ := on_consts hinv0
  have hfail : ∀ t : State, t.pc = base + Stage2Labels.fail → NumKeeps s t →
      fastMant (numRd c) p = .fail → Run base c entry r t (LiveMemory base c entry d) := by
    intro t ht hk hm
    rw [on_fail_r hS (by rw [on_scan_mant c p hm]; rfl)]
    exact on_fail (on_nk hinv0 hk) ht hk.1
  unfold Run
  refine NumMant.num_entry_obj base c entry d s p hwf hp hpc hrun c0 hx9 hx10 c21 v16 v17 v18 v21
    v22 v23 hfail ?_ ?_ ?_
  · -- label `91:`
    intro s1 h1pc hk1' h16 h1x12 h1x11 h1x10 h1v2
    have hi1 := on_nk hinv0 hk1'
    obtain ⟨-, -, d21, d22, d23, w16, w17, -, w19, w20, w21, w22, w23⟩ := on_consts hi1
    refine NumMant.on_num_long_obj base c entry d s1 p hwf hp h1pc hk1'.1 h16 h1x10 h1x12 d21 d22
      d23 h1v2 w16 w17 w19 w20 w21 w22 w23 ?_ ?_ ?_
    · intro t ht hk hm
      rw [on_fail_r hS (by rw [on_scan_mant c p hm]; rfl)]
      exact on_fail (on_nk hi1 hk) ht hk.1
    · intro t ht hk h11 _
      exact hgen t ht hk.1 (on_nk hi1 hk) (by rw [hk.2.2.1 _ (by simp), hk1'.2.2.1 _ (by simp)]; exact hx9)
        (h11.trans h1x11)
    · intro t v q ht hk h11 hm h14 h13 h12
      exact on_int_tail hSlow hS hexp (on_nk hi1 hk) ht hk.1
        (by rw [hk.2.2.1 _ (by simp), hk1'.2.2.1 _ (by simp)]; exact hx9) hm h14 (h11.trans h1x11)
        h13 h12
  · -- label `4:`
    intro s1 h1pc hk1' h1 hlt hz hdot h1x12 h1x11 h1x14 h1x13 h1x10 _ h1v2
    have hi1 := on_nk hinv0 hk1'
    obtain ⟨-, e7, e21, -, -, -, -, e18, -, -, e21v, e22v, e23v⟩ := on_consts hi1
    refine NumFrac.num_frac_short_obj base c entry d s1 p _ _ hwf hp rfl rfl h1pc hk1'.1 h1 hlt hz
      hdot e7 h1x12 h1x14 h1x13 e21 h1v2 e18 e21v e22v e23v ?_ ?_ ?_
    · -- label `41:`
      intro s2 h2pc hk2 hfull h2x12 h2x11 h2x14 h2x10 h2v2
      have hi2 := on_nk hi1 hk2
      obtain ⟨-, -, g21, g22, g23, u16, u17, -, u19, u20, u21, u22, u23⟩ := on_consts hi2
      refine NumFrac.num_frac_long_obj base c entry d s2 p _ _ hwf hp rfl rfl h2pc hk2.1 h1 hlt hz
        hdot hfull (h2x10.trans h1x10) (h2x12.trans h1x12) (h2x14.trans h1x14) g21 g22 g23
        (h2v2.trans h1v2) u16 u17 u19 u20 u21 u22 u23 ?_ ?_ ?_
      · intro t ht hk h11 _
        exact hgen t ht hk.1 (on_nk hi2 hk)
          (by rw [hk.2.2.1 _ (by simp), hk2.2.2.1 _ (by simp), hk1'.2.2.1 _ (by simp)]; exact hx9)
          (h11.trans (h2x11.trans h1x11))
      · intro t ht hk hm
        rw [on_fail_r hS (by rw [on_scan_mant c p hm]; rfl)]
        exact on_fail (on_nk hi2 hk) ht hk.1
      · intro t sig f q ht hk hm h14 h13 h11 h12 h10
        exact on_long_tail hS h21 h22 h23 hexp (on_nk hi2 hk) ht hk.1
          (by rw [hk.2.2.1 _ (by simp), hk2.2.2.1 _ (by simp), hk1'.2.2.1 _ (by simp)]; exact hx9)
          hm h14 h13 (h11.trans (h2x11.trans h1x11)) h12 h10
    · intro t ht hk hm
      rw [on_fail_r hS (by rw [on_scan_mant c p hm]; rfl)]
      exact on_fail (on_nk hi1 hk) ht hk.1
    · intro t sig fl q ht hk hm h14 h13 h11 h12 h10 hv1
      exact on_short_tail hSlow hS hexp (on_nk hi1 hk) ht hk.1
        (by rw [hk.2.2.1 _ (by simp), hk1'.2.2.1 _ (by simp)]; exact hx9) hm h14 h13
        (h11.trans h1x11) h12 h10 hv1
  · -- label `50:`
    intro t v q ht hk hm h14 h11 h13 h12
    exact on_int_tail hSlow hS hexp (on_nk hinv0 hk) ht hk.1
      (by rw [hk.2.2.1 _ (by simp)]; exact hx9) hm h14 h11 h13 h12

end SimdJson.Stage2
