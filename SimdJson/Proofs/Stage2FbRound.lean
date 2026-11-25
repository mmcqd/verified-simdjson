import SimdJson.Proofs.FbRound.Pack

/-!
# The exact fallback's long division (`.Lfb_find_eb` to `.Lfb_emit` / `.Lfb_fail`)

`fb_round : FbRoundStatement` (`Fb/RoundSpec.lean`): the code from `0x23d4` computes
`bigRound n fe` (`Model/Stage2Number.lean`). Pieces in `FbRound/`:

* `Arith`: `bigRound` through named pieces; the bracket `2^eb ≤ value < 2^(eb+1)`; every
  value stays below `2^2816`; `N' < D' · 2^53`;
* `Calls`: the `bl .Lbig_*` calls over the frame;
* `Eb`: the bit lengths, the aligned comparison and the `eb` exits;
* `Align`: `exp2`, slot 3, `k`, the shift of `N` or `D`, `T = D << 52`;
* `Loop`: the 53-step restoring division;
* `Round`: round half to even;
* `Pack`: carry, subnormal, normal, overflow and sign.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

theorem fb_round : FbRoundStatement := by
  intro tpc post base a sc N D T R s n fe hpc hrun hsp halign _ hsc1 hn0 hn hfe1 hfe2 hval hN hD
    kemit kfail
  have H : FrHyp n fe := ⟨hn0, hn, hfe1, hfe2, hval⟩
  have hk0 := Keeps.refl fbRoundWs s hrun
  show SepWP (stage2WordsProgram base) tpc s (frMem a sc N D T R) post
  refine fr_eb base a sc N D T R s s n fe H hpc hk0 hsp halign hsc1 hN hD ?_ ?_ ?_
  · -- `eb > 1023`: infinity
    intro hbig t T' hpct hkt
    exact kfail (by rw [fr_bigRound, if_pos hbig]) t sc N D T' hpct hkt
  · -- `eb < -1075`: zero
    intro hsm t T' hpct hkt
    refine fb_ret_zero base t a sc _ hpct hkt.1 (hkt.2.1.trans hsp) halign ?_
    intro t2 hpc2 hrun2 hsp2 hregs hx14 hv
    have hk2 : Keeps fbRoundWs s t2 :=
      Keeps.trans hkt (Keeps.mono (ws := [.x14])
        ⟨hrun2, hsp2.trans (hkt.2.1.trans hsp).symm, fun r hr => hregs r (by simpa using hr), hv⟩
        (by simp [fbRoundWs]))
    exact kemit 0 (by rw [fr_bigRound, if_neg (by omega), if_pos hsm]) t2 sc N D T' hpc2 hk2 rfl
      (by rw [hx14]; simp)
  · intro he1 he2 t T' hpct hkt h24 h28
    refine fr_align base a sc N D T' R s t n fe H he1 he2 hpct hkt hsp halign h24 h28 hN hD ?_
    intro t1 N1 D1 hpc1 hk1 hN1 hD1
    have hT := fr_T_lt H he1 he2
    refine fr_div_init base a _ N1 D1 T' R s t1 hpc1 hk1 hsp
      (by rw [hD1]; exact fb_cap_lt _ 2610 hT (by omega)) ?_
    intro t2 T2 hpc2 hk2 h26 h27 hT2
    have hq0 := fr_q0_lt H he1 he2
    refine fr_div_loop base a _ D1 R s (frD' n fe) (frN' n fe) fr_D'_pos hsp hD1 ?_ 52 (by omega)
      t2 N1 T2 0 (frN' n fe) hpc2 hk2 (by rw [h26]) h27 hN1 (by rw [hT2, hD1]) (by simp)
      (fr_div_lt H he1 he2)
    intro t3 N3 T3 hpc3 hk3 h26' hN3
    refine fr_round base a _ N3 D1 T3 R s t3 _ _ (frD' n fe) hq0 hpc3 hk3 hsp h26' hN3 hD1
      (fb_cap_lt _ 2610 (fr_rem2_lt H he1 he2) (by omega)) ?_
    intro t4 N4 hpc4 hk4 h26''
    have hx := fr_exp2_range he1 he2
    have hqle := frQ_le (frN' n fe / frD' n fe) (frN' n fe % frD' n fe) (frD' n fe)
    refine fr_pack base a _ N4 D1 T3 R s t4 _ (frExp2 n fe) (by omega) hx.1 hx.2.1 hpc4 hk4 hsp
      halign h26'' rfl ?_ ?_
    · intro bits hb t5 hpc5 hk5 h14
      exact kemit bits (by rw [fr_bigRound, if_neg (by omega), if_neg (by omega)]; exact hb)
        t5 _ N4 D1 T3 hpc5 hk5 rfl h14
    · intro hb t5 hpc5 hk5
      exact kfail (by rw [fr_bigRound, if_neg (by omega), if_neg (by omega)]; exact hb)
        t5 _ N4 D1 T3 hpc5 hk5

end SimdJson.Stage2
