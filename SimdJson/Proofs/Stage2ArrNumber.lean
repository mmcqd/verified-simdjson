import SimdJson.Proofs.ArrNum.LongTail
import SimdJson.Proofs.ArrNum.LongInt
import SimdJson.Proofs.Stage2NumMantInt
import SimdJson.Proofs.Stage2NumMantFrac

/-!
# Stage 2: numbers in arrays (`.La_num`)

`arr_number`: the expansion `NUMBER 0, .Larray_continue` at `.La_num` (`0x2d8`–`0x8e8`). The
mantissa phase (`NumMant.num_entry_arr`, `NumMant.an_num_long_arr` — a copy of the frozen
`num_long_arr` that also says `x11` is unchanged —, `NumFrac.num_frac_short_arr`,
`NumFrac.num_frac_long_arr`) reaches `.Lfail`, label `9:` (`an_generic`) or one of the three
tails (`an_int_tail`, `an_short_tail`, `an_long_tail`); the tails go on through the exponent
parser (`an_exp_tail`) and the inline conversions (`an_el21`, `an_el22`, `an_el23`) to the three
continuations after the number (`an_after_comma`, `an_after_close`, `an_after_cont`). Together
they compute `fastNumber`, which `fast_number` relates to the model's step (`an_next_emit`).

Pieces (in `ArrNum/`): `Model`, `After`, `Close`, `Decodes`, `Bounds`, `Ctx`, `IntTail`,
`ShortTail`, `ElPaths`, `ElSites`, `Generic`, `ExpTail`, `LongTail`, `LongInt`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  fastMant fastScan fastExp Mant index_facts fastScan_eq_mant)
open SimdJson.Stage2.NumMant (numRd negBit NumKeeps)

set_option maxHeartbeats 2000000 in
/-- **Numbers in arrays**: `.La_num`. -/
theorem arr_number (hEl : ElRoutineStatement) (hGen : GenericRoutineStatement) :
    ArrNumberStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | arrValue p => ?_
  | _ => simp [arrValueOf] at happ
  have hcls : classAt (inputOf c.input) p ∈ [1, 8] := happ
  have hctx : AnCtx base c entry σ d s r p := ⟨hwf, hcls, hinv, hres, hcont⟩
  have hp := hctx.p_lt
  have hpc : s.pc = base + Stage2Labels.a_num := by
    rw [hinv.pc]; simp only [ctlPC, arrHandler]
    rw [if_pos (by have h := hcls; simpa [classAt] using h)]
  have hx9 := (hinv.x9 p (Or.inl rfl)).1
  have hx10 := (hinv.x9 p (Or.inl rfl)).2
  have hrun := hinv.running
  have hfailA : ∀ t : State, t.pc = base + Stage2Labels.fail → AnKeeps s t →
      fastMant (numRd c) p = .fail → Run base c entry r t (LiveMemory base c entry d) := by
    intro t ht hk hm
    rw [hctx.none_of (an_fail_fast c hwf p hp (an_fast_fail (by rw [fastScan_eq_mant, hm]; rfl)))]
    exact an_fail_at hctx hk ht
  have hexp : ∀ (t : State) (sig : Nat) (ebase : Int) (x : Nat), t.pc = base + 0x6dc#64 →
      AnKeeps s t → t.readReg64 .x12 = c.buf + BitVec.ofNat 64 x → x ≤ p + 22 →
      t.readReg64 .x14 = BitVec.ofNat 64 sig → sig < 2 ^ 64 →
      t.readReg64 .x13 = BitVec.ofInt 64 ebase → -100 ≤ ebase → ebase ≤ 0 →
      t.readReg64 .x11 = negBit (numRd c) p →
      fastScan (numRd c) p = fastExp (numRd c) sig ebase x →
      Run base c entry r t (LiveMemory base c entry d) :=
    fun t sig ebase x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      an_exp_tail hEl hGen base c entry σ d s r p hctx t sig ebase x h1 h2 h3 h4 h5 h6 h7 h8 h9
        h10 h11
  have hint : ∀ (t : State) (v q : Nat), t.pc = base + 0x368#64 → AnKeeps s t →
      fastMant (numRd c) p = .int v q → t.readReg64 .x14 = BitVec.ofNat 64 v →
      t.readReg64 .x11 = negBit (numRd c) p →
      t.readReg64 .x13 = (numRd c q).toBitVec.zeroExtend 64 →
      t.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      Run base c entry r t (LiveMemory base c entry d) := by
    intro t v q ht hk hm h14 h11 h13 h12
    have hB := an_mant_int _ _ _ _ hm
    exact an_int_tail base c entry σ d s r p hctx t v q ht hk hm h14 h11 h13 h12
      (fun he s' h1 h2 h3 h4 h5 h6 => hexp s' v 0 q h1 h2 h5 (by omega) h3
        (Nat.lt_trans hB.1 (by decide)) h4 (by omega) (by omega) h6
        ((an_int_model c p v q hm).2.2 he))
  unfold Run
  refine NumMant.num_entry_arr base c entry d s p hwf hp hpc hrun hinv.x0 hx9 hx10 hinv.x21
    hinv.v16 hinv.v17 hinv.v18 hinv.v21 hinv.v22 hinv.v23
    (fun t ht hk hm => hfailA t ht (an_keeps_num hk) hm) ?_ ?_ ?_
  · -- label `91:`
    intro s1 h1pc hk1 h16 h1x12 h1x11 h1x10 h1v2
    have K1 := an_keeps_num hk1
    refine NumMant.an_num_long_arr base c entry d s1 p hwf hp h1pc hk1.1 h16 h1x10 h1x12
      (by rw [K1.2.2.1 _ (by simp)]; exact hinv.x21) (by rw [K1.2.2.1 _ (by simp)]; exact hinv.x22) (by rw [K1.2.2.1 _ (by simp)]; exact hinv.x23) h1v2
      (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v16) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v17) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v19) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v20) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v21)
      (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v22) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v23) ?_ ?_ ?_
    · intro t ht hk hm; exact hfailA t ht (K1.trans (an_keeps_num hk)) hm
    · intro t ht hk h11 _
      exact an_generic hGen base c entry σ d s r p hctx t ht (K1.trans (an_keeps_num hk))
        (h11.trans h1x11)
    · intro t v q ht hk h11 hm h14 h13 h12
      exact hint t v q ht (K1.trans (an_keeps_num hk)) hm h14 (h11.trans h1x11) h13 h12
  · -- label `4:`
    intro s1 h1pc hk1 h1 hlt hz hdot h1x12 h1x11 h1x14 h1x13 h1x10 _ h1v2
    have K1 := an_keeps_num hk1
    refine NumFrac.num_frac_short_arr base c entry d s1 p _ _ hwf hp rfl rfl h1pc hk1.1 h1 hlt hz
      hdot (by rw [K1.2.2.1 _ (by simp)]; exact hinv.x7) h1x12 h1x14 h1x13 (by rw [K1.2.2.1 _ (by simp)]; exact hinv.x21) h1v2 (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v18) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v21)
      (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v22) (by rw [K1.2.2.2 _ (by decide)]; exact hinv.v23) ?_ (fun t ht hk hm => hfailA t ht (K1.trans (an_keeps_num hk)) hm) ?_
    · -- label `41:`
      intro s2 h2pc hk2 hfull h2x12 h2x11 h2x14 h2x10 h2v2
      have K2 := K1.trans (an_keeps_num hk2)
      refine NumFrac.num_frac_long_arr base c entry d s2 p _ _ hwf hp rfl rfl h2pc hk2.1 h1 hlt hz
        hdot hfull (h2x10.trans h1x10) (h2x12.trans h1x12) (h2x14.trans h1x14)
        (by rw [K2.2.2.1 _ (by simp)]; exact hinv.x21) (by rw [K2.2.2.1 _ (by simp)]; exact hinv.x22) (by rw [K2.2.2.1 _ (by simp)]; exact hinv.x23) (h2v2.trans h1v2)
        (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v16) (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v17) (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v19) (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v20) (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v21)
        (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v22) (by rw [K2.2.2.2 _ (by decide)]; exact hinv.v23) ?_
        (fun t ht hk hm => hfailA t ht (K2.trans (an_keeps_num hk)) hm) ?_
      · intro t ht hk h11 _
        exact an_generic hGen base c entry σ d s r p hctx t ht (K2.trans (an_keeps_num hk))
          (h11.trans (h2x11.trans h1x11))
      · intro t sig f q ht hk hm h14 h13 h11 h12 h10
        exact an_long_tail hEl hGen base c entry σ d s r p hctx t sig f q ht
          (K2.trans (an_keeps_num hk)) hm h14 h13 (h11.trans (h2x11.trans h1x11)) h12 h10
    · intro t sig fl q ht hk hm h14 h13 h11 h12 h10 hv1
      have hB := an_mant_fracS _ _ _ _ _ hm
      exact an_short_tail base c entry σ d s r p hctx t sig fl q ht (K1.trans (an_keeps_num hk))
        hm h14 h13 (h11.trans h1x11) h12 h10 hv1
        (fun he s' h1 h2 h3 h4 h5 h6 => hexp s' sig _ q h1 h2 h5 (by omega) h3
          (Nat.lt_trans hB.1 (by decide)) h4 (by omega) (by omega) h6
          ((an_fracS_model c p sig fl q hm).2.2 he))
  · -- label `50:`
    intro t v q ht hk hm h14 h11 h13 h12
    exact hint t v q ht (an_keeps_num hk) hm h14 h11 h13 h12

end SimdJson.Stage2
