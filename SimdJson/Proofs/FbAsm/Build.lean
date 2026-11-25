import SimdJson.Proofs.FbAsm.Segs
import SimdJson.Proofs.Fb.RoundSpec

/-!
# Exact fallback assembly: from `0x2334` (after the `sci` checks) to the exits of the long division

`fa_nd_init`, `fb_chunk_loop`, `fb_apply_pow5`, then `FbRoundStatement`. The frame is kept in
the order the long division takes it (`faB`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Model.Stage2 (bigRound)

/-- Every register the routine writes between the prologue and the epilogue. -/
abbrev faWs : List Reg :=
  [.x10, .x11, .x12, .x14, .x15, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x30]

/-- The frame (slots, `N`, `D`, `T`, digit bytes) and the rest `R0`, in the long division's order. -/
def faB (a : BitVec 64) (sc N D T : Nat → BitVec 64) (dg : List (BitVec 8)) (R0 : SepProp) :
    SepProp :=
  fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗
    (u64Buf (a + 864#64) 44 T ∗ (((a + 1216#64) ↦ₛ dg) ∗ R0))))

theorem fa_slot1_0 (sc : Nat → BitVec 64) (v : BitVec 64) :
    (fun i => if i = 1 then v else sc i) 0 = sc 0 := rfl

theorem fa_slot1_1 (sc : Nat → BitVec 64) (v : BitVec 64) :
    (fun i => if i = 1 then v else sc i) 1 = v := rfl

/-- **The build of `N`, `D` and the long division**, from `0x2334`. -/
theorem fa_build (hRound : FbRoundStatement) {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a tb : BitVec 64) (R0 : SepProp) (s0 t : State) (sc N D T : Nat → BitVec 64)
    (dg : List (BitVec 8)) (digs : List Nat) (fe : Int)
    (hpc : t.pc = base + 0x2334#64) (hk : Keeps faWs s0 t) (hsp : s0.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h21 : t.readReg64 .x21 = a + 1216#64) (h22 : t.readReg64 .x22 = BitVec.ofNat 64 digs.length)
    (h24 : t.readReg64 .x24 = BitVec.ofInt 64 fe) (h7 : t.readReg64 .x7 = tb)
    (hdg : FbDigs dg digs) (hok : FaOk digs) (hpos : 0 < digs.length) (hlen : digs.length ≤ 769)
    (hs1 : -325 ≤ fe + digs.length - 1) (hs2 : fe + digs.length - 1 ≤ 309)
    (hsc : sc 0 = 0#64 ∨ sc 0 = 1#64)
    (htab : ∀ k, k < 20 →
      SepLoad64 (tb + BitVec.ofNat 64 (13232 + 8 * k)) R0 (BitVec.ofNat 64 (10 ^ k)))
    (kret : ∀ bits, bigRound (fbVal digs) fe = some bits →
      ∀ (u : State) (sc' N' D' T' : Nat → BitVec 64), u.pc = base + 0x2570#64 → Keeps faWs s0 u →
        sc' 0 = sc 0 → u.readReg64 .x14 = (sc 0 <<< 63) ||| BitVec.ofNat 64 bits →
        SepWP (stage2WordsProgram base) tpc u (faB a sc' N' D' T' dg R0) post)
    (kfail : bigRound (fbVal digs) fe = none →
      ∀ (u : State) (sc' N' D' T' : Nat → BitVec 64), u.pc = base + 0x25a8#64 → Keeps faWs s0 u →
        SepWP (stage2WordsProgram base) tpc u (faB a sc' N' D' T' dg R0) post) :
    SepWP (stage2WordsProgram base) tpc t (faB a sc N D T dg R0) post := by
  have hrun := hk.1
  have hspt : t.sp = a := hk.2.1.trans hsp
  have hdec := faOk_dec hok
  have hval := fa_val_lt hok
  have hfe := fb_fe_range digs.length fe (by omega) hlen hs1 hs2
  rw [show faB a sc N D T dg R0 = u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 864#64) 44 T ∗ (((a + 1216#64) ↦ₛ dg) ∗ R0)))) from by
    unfold faB; ac_rfl]
  refine fa_nd_init base a N D _ t hpc hrun hspt halign ?_
  intro t1 N1 D1 hpc1 hk1 h21a h25 hN1 hD1
  rw [show u64Buf (a + 160#64) 44 N1 ∗ (u64Buf (a + 512#64) 44 D1 ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 864#64) 44 T ∗ (((a + 1216#64) ↦ₛ dg) ∗ R0)))) =
      ((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N1 ∗
        (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D1 ∗ (u64Buf (a + 864#64) 44 T ∗ R0)))) from by
    ac_rfl]
  have htab' : ∀ (N' : Nat → BitVec 64) (k : Nat), k < 20 →
      SepLoad64 (tb + BitVec.ofNat 64 (13232 + 8 * k))
        (((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N' ∗
          (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D1 ∗ (u64Buf (a + 864#64) 44 T ∗ R0)))))
        (BitVec.ofNat 64 (10 ^ k)) := fun N' k hk' =>
    SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
      (htab k hk')))))
  refine fb_chunk_loop base a tb _ dg digs hdg hdec hlen t h22 h7 hspt htab' digs.length 0 N1 t1
    (by omega) (by omega) hpc1 hk1 (h21a.trans h21) (by rw [h25]; try rfl) (by rw [hN1]; try rfl) ?_
  intro t2 N2 hk2 hpc2 hN2
  have hk02 : Keeps faWs s0 t2 := Keeps.trans hk (Keeps.mono hk2 (by simp))
  have h24b : t2.readReg64 .x24 = BitVec.ofInt 64 fe := (hk2.2.2.1 .x24 (by simp)).trans h24
  rw [show ((a + 1216#64) ↦ₛ dg) ∗ (u64Buf (a + 160#64) 44 N2 ∗
      (fbSlotCells a sc ∗ (u64Buf (a + 512#64) 44 D1 ∗ (u64Buf (a + 864#64) 44 T ∗ R0)))) =
      fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N2 ∗ (u64Buf (a + 512#64) 44 D1 ∗
        (u64Buf (a + 864#64) 44 T ∗ (((a + 1216#64) ↦ₛ dg) ∗ R0)))) from by ac_rfl]
  refine fb_apply_pow5 base a sc N2 D1 _ t2 (fbVal digs) fe hpc2 hk02.1 (hk02.2.1.trans hsp) halign
    h24b hfe.1 hfe.2 hN2 hD1 (fa_cap (fbVal digs) digs.length fe hval hlen hs2) ?_
  intro t3 N3 D3 hpc3 hk3 hN3 hD3
  have hk03 : Keeps faWs s0 t3 := Keeps.trans hk02 (Keeps.mono hk3 (by simp))
  refine hRound base a (fun i => if i = 1 then BitVec.ofInt 64 fe else sc i) N3 D3 T _ t3
    (fbVal digs) fe hpc3 hk03.1 (hk03.2.1.trans hsp) halign (by rw [if_neg (by decide)]; exact hsc)
    (fa_slot1_1 _ _) (fa_val_pos hok hpos) (fa_n_lt _ _ hval hlen) hfe.1 hfe.2
    (fa_value_bound _ _ fe hval hs2) hN3 hD3 ?_ ?_
  · intro bits hb u sc' N' D' T' hpcu hku hsc' hx14
    exact kret bits hb u sc' N' D' T' hpcu (Keeps.trans hk03 (Keeps.mono hku (by simp [fbRoundWs])))
      (hsc'.trans (fa_slot1_0 _ _)) (by rw [hx14]; rfl)
  · intro hb u sc' N' D' T' hpcu hku
    exact kfail hb u sc' N' D' T' hpcu (Keeps.trans hk03 (Keeps.mono hku (by simp [fbRoundWs])))

end SimdJson.Stage2
