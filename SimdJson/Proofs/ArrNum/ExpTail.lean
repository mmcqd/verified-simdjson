import SimdJson.Proofs.ArrNum.Generic

/-!
# The array number handler: the exponent (label `6:`, `0x6dc`) and what follows it

`fast_exp_arr` (the inline exponent parser) exits to `.Lfail`, to label `9:` (four or more
exponent digits) or to `0x784` with the exponent and the byte after it; there
`cmp w10, #','; b.eq 21b; cmp w10, #']'; b.eq 22f; ldrb w15, [x25, x10]; cbz w15, .Lfail; b 23f`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp isTerminator isExpChar FastScan
  FastResult signBit elFast elSlow elInline)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit padByte_eq)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem an_fast_fail {c : Call} {p : Nat} (h : fastScan (numRd c) p = .fail) :
    fastNumber (inputOf c.input) (numRd c) p = .fail := by
  unfold fastNumber; rw [h]

theorem an_el_hnone {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) {sig : Nat} {e : Int} {q : Nat}
    (hF : fastScan (numRd c) p = .el sig e q) :
    elFast (inputOf c.input) p (numRd c p == 0x2d) sig e = none → r = none := fun h =>
  hctx.none_of (an_fail_fast c hctx.wf p hctx.p_lt (by rw [an_el_model c p sig e q hF, h]))

theorem an_el_hJ_comma {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) {sig : Nat} {e : Int} {q : Nat}
    (hF : fastScan (numRd c) p = .el sig e q) (hq : numRd c q = 0x2c) :
    AnElJoin base c entry σ r p sig e (base + 0x60c#64) := fun bits d' t hb hi hp =>
  an_join_comma hctx (.double bits) q hq (by rw [an_el_model c p sig e q hF, hb]) d' t hi hp

theorem an_el_hJ_close {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) {sig : Nat} {e : Int} {q : Nat}
    (hF : fastScan (numRd c) p = .el sig e q) (hq : numRd c q = 0x5d) :
    AnElJoin base c entry σ r p sig e (base + 0x830#64) := fun bits d' t hb hi hp =>
  an_join_close hctx (.double bits) q hq (by rw [an_el_model c p sig e q hF, hb]) d' t hi hp

theorem an_el_hJ_cont {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) {sig : Nat} {e : Int} {q : Nat}
    (hF : fastScan (numRd c) p = .el sig e q) :
    AnElJoin base c entry σ r p sig e (base + Stage2Labels.array_continue) :=
  fun bits d' t hb hi hp =>
    an_join_cont hctx (.double bits) q (by rw [an_el_model c p sig e q hF, hb]) d' t hi hp

theorem an_nbeq32 (b : UInt8) (k : Nat) (h : b.toNat ≠ k) (hk : k < 256) :
    ¬ ((BitVec.zeroExtend 32 b.toBitVec == BitVec.ofNat 32 k) = true) := by
  have := an_bne32 b k h hk
  simpa [bne] using this

set_option maxHeartbeats 1000000 in
theorem an_exp_tail (hEl : ElRoutineStatement) (hGen : GenericRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig : Nat) (ebase : Int) (x : Nat)
    (hpc : s.pc = base + 0x6dc#64) (hk : AnKeeps s₀ s)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 x) (hx : x ≤ p + 22)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 ebase) (heb1 : -100 ≤ ebase) (heb2 : ebase ≤ 0)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hS : fastScan (numRd c) p = fastExp (numRd c) sig ebase x) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hp := hctx.p_lt
  have hwf := hctx.wf
  unfold Run
  refine fast_exp_arr base c entry d s (numRd c) sig ebase x hwf hpc hk.1
    (fun i _ => (padByte_eq c i).symm) hx12 (by omega) hx14 hx13 ?_ ?_ ?_
  · intro hf s' hpc' hkv
    rw [hctx.none_of (an_fail_fast c hwf p hp (an_fast_fail (hS.trans hf)))]
    exact an_fail_at hctx (an_keeps_el hk hkv (by simp) (by simp)) hpc'
  · intro _ s' hpc' hkv
    exact an_generic hGen base c entry σ d s₀ r p hctx s' hpc'
      (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
  · intro e q hfe hq1 hq2 he1 he2 s' hpc' hkv h14 h13 h10
    have hk' := an_keeps_el hk hkv (by simp) (by simp)
    have h11 : s'.readReg64 .x11 = negBit (numRd c) p := by
      rw [hkv.2.2.1 .x11 (by simp)]; exact hx11
    have hrun := hk'.1
    have hf0 := stage2_fetch base an_decode_0x784
    have hf1 := stage2_fetch base an_decode_0x788
    wp_step
    wp_step
    have he1' : -2 ^ 63 ≤ e := by omega
    have he2' : e < 2 ^ 63 := by omega
    have h25 : s'.readReg64 .x25 = c.tables + 256#64 := (hk'.2.2.1 .x25 (by simp)).trans hctx.inv.x25
    have hel : isTerminator (numRd c q) = true → fastScan (numRd c) p = .el sig e q :=
      fun ht => hS.trans (hfe.trans (if_pos ht))
    by_cases hc : numRd c q = 0x2c
    · have hF := hel (by rw [hc]; exact an_term_comma)
      rw [if_pos (by rw [hc]; decide)]
      exact an_el21 hEl base c entry σ d s₀ r p hctx _ sig e (by simp) (by an_keeps hk')
        (by regs_simp [h14]) hsig (by regs_simp [h13]) he1' he2' (by regs_simp [h11])
        (an_el_hnone hctx hF) (an_el_hJ_comma hctx hF hc)
    rw [if_neg (an_nbeq32 _ 44 (an_ne_toNat hc) (by decide))]
    have hf2 := stage2_fetch base an_decode_0x78c
    have hf3 := stage2_fetch base an_decode_0x790
    wp_step
    wp_step
    by_cases hd : numRd c q = 0x5d
    · have hF := hel (by rw [hd]; exact an_term_close)
      rw [if_pos (by rw [hd]; decide)]
      exact an_el22 hEl base c entry σ d s₀ r p hctx _ sig e (by simp) (by an_keeps hk')
        (by regs_simp [h14]) hsig (by regs_simp [h13]) he1' he2' (by regs_simp [h11])
        (an_el_hnone hctx hF) (an_el_hJ_close hctx hF hd)
    rw [if_neg (an_nbeq32 _ 93 (an_ne_toNat hd) (by decide))]
    have hf4 := stage2_fetch base an_decode_0x794
    have hf5 := stage2_fetch base an_decode_0x798
    have hf6 := stage2_fetch base an_decode_0x79c
    refine step_ldrb_reg (by simp) (by simp [hrun]) hf4 (by regs_simp [h25])
      (by regs_simp [h10]; apply BitVec.eq_of_toNat_eq; simp)
      (load_term base c entry d (numRd c q).toNat (UInt8.toNat_lt _)) rfl ?_
    have ht01 : Stage2Tables.terminator (numRd c q).toNat = 0 ∨
        Stage2Tables.terminator (numRd c q).toNat = 1 := by
      unfold Stage2Tables.terminator; split <;> simp
    rcases ht01 with ht | ht
    · rw [ht]
      wp_step
      have hTf : isTerminator (numRd c q) = false := by simp [isTerminator, ht]
      have hfl : fastScan (numRd c) p = .fail := by
        rw [hS, hfe, if_neg (by simp [hTf])]
      rw [hctx.none_of (an_fail_fast c hwf p hp (an_fast_fail hfl))]
      exact an_fail_at hctx (by an_keeps hk') (by simp [Stage2Labels.fail])
    · rw [ht]
      wp_step
      have hF := hel (by simp [isTerminator, ht])
      refine step_b (by simp) (by simp [hrun]) hf6 ?_
      exact an_el23 hEl base c entry σ d s₀ r p hctx _ sig e (by simp) (by an_keeps hk')
        (by regs_simp [h14]) hsig (by regs_simp [h13]) he1' he2' (by regs_simp [h11])
        (an_el_hnone hctx hF) (an_el_hJ_cont hctx hF)

end SimdJson.Stage2
