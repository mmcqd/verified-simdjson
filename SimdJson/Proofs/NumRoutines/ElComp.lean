import SimdJson.Proofs.NumRoutines.ElTail

/-!
# `.Leisel_lemire_fast` from `0x1d78`: the exits, classified by `elMainR`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (ElResult)

/-- **The body** (`0x1d78` on, exponent in range, significand non-zero). -/
theorem el_body {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (P : SepProp) (s : State) (sig e sb tb thi tlo : BitVec 64)
    (hpc : s.pc = base + 0x1d78#64) (hrun : s.status = .Running)
    (h14 : s.readReg64 .x14 = sig) (h10 : s.readReg64 .x10 = e) (h11 : s.readReg64 .x11 = sb)
    (h7 : s.readReg64 .x7 = tb) (hl1 : SepLoad64 (tb + 8192#64 + (e <<< 4)) P thi)
    (hl2 : SepLoad64 (tb + 8192#64 + (e <<< 4) + 8#64) P tlo)
    (kzero : ∀ t, elMainR sig e thi tlo = .zero → t.pc = base + 0x1e18#64 → ElKeeps s t →
      t.readReg64 .x11 = sb → SepWP (stage2WordsProgram base) tpc t P post)
    (kfb : ∀ t, elMainR sig e thi tlo = .fallback → t.pc = base + 0x2174#64 → ElKeeps s t →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kfail : ∀ t, elMainR sig e thi tlo = .infinite → t.pc = base + 0x19d4#64 → ElKeeps s t →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kval : ∀ t (w : BitVec 64), elMainR sig e thi tlo = .value w.toNat →
      t.pc = base + 0x1e0c#64 → ElKeeps s t → t.readReg64 .x14 = w ||| sb →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  refine el_seg2 base P s sig e sb tb thi hpc hrun h14 h10 h11 h7 hl1 ?_
  intro t1 hpc1 hk1 h14a h15a h11a h12a hv0a hv1a hv2a
  refine el_seg3 base P t1 (normBV sig) (normBV sig * thi) (umulh64 (normBV sig) thi)
    (tb + 8192#64 + (e <<< 4)) tlo hpc1 hk1.run h14a h15a h11a hv2a hl2 ?_ ?_
  · intro t2 hi lo hp hpc2 hk2 h11b h15b h14b h12b hv0b hv1b
    have hm : elMainR sig e thi tlo =
        elTailR hi lo ((e * 217706#64).sshiftRight 16 + 1087#64 - sig.clz) e := by
      unfold elMainR; rw [hp]
    generalize (e * 217706#64).sshiftRight 16 + 1087#64 - sig.clz = e0 at *
    have hk12 := hk1.trans hk2
    -- the rounding continuation, shared by `.Lel_round` and the tie path
    have R : ∀ t3 (m e' : BitVec 64), elTailR hi lo e0 e = roundRes (elRound m e') →
        t3.pc = base + 0x1de4#64 → ElKeeps s t3 → t3.readReg64 .x14 = m →
        t3.readReg64 .x12 = e' → t3.readVReg128 1#5 = sb.zeroExtend 128 →
        SepWP (stage2WordsProgram base) tpc t3 P post := by
      intro t3 m e' H hpc3 hk3 h14c h12c hv1c
      refine el_round base P t3 m e' sb hpc3 hk3.run h14c h12c hv1c ?_ ?_
      · intro t4 hr hpc4 hk4
        exact kfail t4 (by rw [hm, H, hr]; rfl) hpc4 (hk3.trans hk4)
      · intro t4 w hr hpc4 hk4 h14d
        exact kval t4 w (by rw [hm, H, hr]; rfl) hpc4 (hk3.trans hk4) h14d
    refine el_head base P t2 hi lo e0 sb hpc2 hk2.run h11b h15b (h12b.trans h12a)
      (hv1b.trans hv1a) ?_ ?_ ?_ ?_
    · intro t3 hle h54 hpc3 hk3 h11c
      exact kzero t3 (by rw [hm]; simp only [elTailR, hle, h54, if_true, if_false, Bool.false_eq_true]) hpc3 (hk12.trans hk3) h11c
    · intro t3 hle h54 hpc3 hk3
      exact kfb t3 (by rw [hm]; simp only [elTailR, hle, h54, if_true, if_false, Bool.false_eq_true]) hpc3 (hk12.trans hk3)
    · intro t3 hle hls hpc3 hk3 h14c h12c hv1c
      exact R t3 _ _ (by simp [elTailR, hle, hls]) hpc3 (hk12.trans hk3) h14c h12c
        (hv1c.trans (hv1b.trans hv1a))
    · intro t3 hle hls hpc3 hk3 h14c h12c h11c h15c hv0c hv1c
      refine el_tie base P t3 _ hi lo e hpc3 hk3.run h14c h11c h15c
        (hv0c.trans (hv0b.trans hv0a)) ?_ ?_
      · intro t4 m ht hpc4 hk4 h14d h12d hv1d
        exact R t4 m _ (by simp only [elTailR, hle, hls, ht, Bool.false_eq_true, if_false, if_true])
          hpc4 ((hk12.trans hk3).trans hk4) h14d (h12d.trans h12c)
          (hv1d.trans (hv1c.trans (hv1b.trans hv1a)))
      · intro t4 ht hpc4 hk4
        exact kfb t4 (by rw [hm]; simp only [elTailR, hle, hls, ht, Bool.false_eq_true, if_false,
          if_true]) hpc4 ((hk12.trans hk3).trans hk4)
  · intro t2 hp hpc2 hk2
    exact kfb t2 (by unfold elMainR; rw [hp]) hpc2 (hk1.trans hk2)

end SimdJson.Stage2
