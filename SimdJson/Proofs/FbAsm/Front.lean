import SimdJson.Proofs.FbAsm.Build
import SimdJson.Proofs.NumRoutines.ElFacts

/-!
# Exact fallback assembly: from `0x2194` (after the prologue) to `.Lfb_emit` or `.Lfb_fail`

`fb_scan`, `fa_post_scan`, then `fa_build` (or `fb_ret_zero` for the two zero results), with
the result stated as `exactFallback`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Model.Stage2 (Input byte fbParse exactFallback bigRound signBit)

theorem fa_isEmpty {l : List Nat} (h : l ≠ []) : l.isEmpty = false := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem fa_keeps_x14 {s u u' : State} (hk : Keeps faWs s u) (hrun : u'.status = .Running)
    (hsp : u'.sp = u.sp) (hr : ∀ r : Reg, r ≠ .x14 → u'.readReg64 r = u.readReg64 r)
    (hv : ∀ i, u'.readVReg128 i = u.readVReg128 i) : Keeps faWs s u' :=
  ⟨hrun, hsp.trans hk.2.1, fun r hr' => by
    rw [hr r (by intro h; subst h; exact hr' (by simp))]; exact hk.2.2.1 r hr',
    fun i => (hv i).trans (hk.2.2.2 i)⟩

theorem fa_sign_bits (neg : Bool) (bits : Nat) (hb : bits < 2 ^ 63) :
    ((if neg then 1#64 else 0#64) <<< 63) ||| BitVec.ofNat 64 bits =
      (UInt64.ofNat (signBit neg + bits)).toBitVec := by
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide +kernel
  have ht : (BitVec.ofNat 64 bits).toNat = bits := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [h63] at hb; omega)]
  rw [BitVec.or_comm, sign_or neg _ (by rw [ht]; exact hb), ht]

theorem fa_sc0 (sc : Nat → BitVec 64) (v : BitVec 64) : fbSc0 sc v 0 = v := rfl

/-- **The routine between its prologue and its epilogue.** -/
theorem fa_front (hRound : FbRoundStatement) {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a bf tb : BitVec 64) (inp : Input) (p : Nat) (R0 : SepProp) (s : State)
    (sc N D T : Nat → BitVec 64) (dg : List (BitVec 8))
    (hdg : dg.length = 784) (hsz : inp.bytes.size < 2 ^ 31)
    (hnw : bf.toNat + inp.bytes.size < 2 ^ 64) (hp : p < inp.bytes.size)
    (hpc : s.pc = base + 0x2194#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (h0 : s.readReg64 .x0 = bf) (h1 : s.readReg64 .x1 = bf + BitVec.ofNat 64 inp.bytes.size)
    (h9 : s.readReg64 .x9 = BitVec.ofNat 64 p) (h7 : s.readReg64 .x7 = tb)
    (hld : ∀ i, i < inp.bytes.size → SepLoad8 (bf + BitVec.ofNat 64 i) R0 (byte inp i).toBitVec)
    (htab : ∀ k, k < 20 →
      SepLoad64 (tb + BitVec.ofNat 64 (13232 + 8 * k)) R0 (BitVec.ofNat 64 (10 ^ k)))
    (kret : ∀ w : UInt64, exactFallback inp p = some w →
      ∀ (u : State) (sc' N' D' T' : Nat → BitVec 64) (dg' : List (BitVec 8)), dg'.length = 784 →
        u.pc = base + 0x2570#64 → Keeps faWs s u → u.readReg64 .x14 = w.toBitVec →
        SepWP (stage2WordsProgram base) tpc u (faB a sc' N' D' T' dg' R0) post)
    (kfail : exactFallback inp p = none →
      ∀ (u : State) (sc' N' D' T' : Nat → BitVec 64) (dg' : List (BitVec 8)), dg'.length = 784 →
        u.pc = base + 0x25a8#64 → Keeps faWs s u →
        SepWP (stage2WordsProgram base) tpc u (faB a sc' N' D' T' dg' R0) post) :
    SepWP (stage2WordsProgram base) tpc s (faB a sc N D T dg R0) post := by
  have hk0 := Keeps.refl faWs s hrun
  generalize hneg : (byte inp p == 0x2d) = neg
  have hsc1 : (if byte inp p == 0x2d then 1#64 else 0#64) = (if neg then 1#64 else 0#64) := by
    rw [hneg]
  have htab15 : ∀ X : SepProp, SepLoad64 (tb + 13352#64)
      (X ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ (u64Buf (a + 864#64) 44 T ∗ R0))))
      (BitVec.ofNat 64 (10 ^ 15)) := fun X =>
    SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (htab 15 (by omega)))))
  rw [show faB a sc N D T dg R0 = ((a + 1216#64) ↦ₛ dg) ∗ (fbSlotCells a sc ∗
      (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗ (u64Buf (a + 864#64) 44 T ∗ R0))))
      from by unfold faB; ac_rfl]
  refine fb_scan base a bf tb inp p sc dg _ s (10 ^ 15) (Nat.le_refl _) (fun _ => Iff.rfl) hnw hp
    hdg hpc hrun hsp halign h0 h1 h9 h7
    (fun i hi => SepLoad8.right (SepLoad8.right (SepLoad8.right (hld i hi)))) htab15 ?_
  intro t1 dg1 hP
  have hpure := fa_parse inp p hsz
  rcases hr : fbParse inp p with ⟨digs, trunc, fe⟩
  rw [hr] at hP hpure
  obtain ⟨hks, hpc1, h21, h22, h23, h24, hdgs, hlen⟩ := hP
  obtain ⟨hok, hfe1, hfe2⟩ := hpure
  have hEq := fa_exact_eq inp p digs trunc fe hr
  rw [hneg] at hEq
  have hk01 : Keeps faWs s t1 := Keeps.mono hks (by simp)
  -- the frame in the long division's order, for any slots and digit bytes
  have hB : ∀ (sc1 : Nat → BitVec 64) (dg2 : List (BitVec 8)),
      ((a + 1216#64) ↦ₛ dg2) ∗ (fbSlotCells a sc1 ∗ (u64Buf (a + 160#64) 44 N ∗
        (u64Buf (a + 512#64) 44 D ∗ (u64Buf (a + 864#64) 44 T ∗ R0)))) =
      faB a sc1 N D T dg2 R0 := fun sc1 dg2 => by unfold faB; ac_rfl
  -- `.Lfb_ret_zero`, for a signed zero result
  have kzero : exactFallback inp p = some (UInt64.ofNat (signBit neg)) →
      ∀ (u : State) (dg2 : List (BitVec 8)), dg2.length = 784 → u.pc = base + 0x259c#64 →
        Keeps faWs s u →
        SepWP (stage2WordsProgram base) tpc u
          (faB a (fbSc0 sc (if byte inp p == 0x2d then 1#64 else 0#64)) N D T dg2 R0) post := by
    intro hw u dg2 hl2 hpcu hku
    unfold faB
    refine fb_ret_zero base u a _ _ hpcu hku.1 (hku.2.1.trans hsp) halign ?_
    intro u' hpc' hrun' hsp' hr' hx14 hv'
    exact kret _ hw u' _ N D T dg2 hl2 hpc'
      (fa_keeps_x14 hku hrun' (hsp'.trans (hku.2.1.trans hsp).symm) hr' hv')
      (by rw [hx14, fa_sc0, hsc1, sign_zero])
  refine fa_post_scan base a _ dg1 t1 digs trunc fe hpc1 hk01.1 h21 h22 h23 h24 hdgs
    (faOk_dec hok) hlen hfe1 hfe2 ?_ ?_ ?_ ?_
  · -- no significant digit: `±0`
    intro h0' u hpcu hku
    have hw : exactFallback inp p = some (UInt64.ofNat (signBit neg)) := by
      rw [hEq, h0']; rfl
    rw [hB]
    exact kzero hw u dg1 hdgs.1 hpcu (Keeps.trans hk01 (Keeps.mono hku (by simp)))
  · -- `sci > 309`: infinite
    intro hne hgt u dg2 hl2 hpcu hku
    rw [hB]
    have hw : exactFallback inp p = none := by
      rw [hEq, fa_isEmpty hne, if_neg (by simp), if_pos hgt]
    exact kfail hw u _ N D T dg2 hl2 hpcu (Keeps.trans hk01 (Keeps.mono hku (by simp)))
  · -- `sci < -325`: `±0`
    intro hne hlt u dg2 hl2 hpcu hku
    rw [hB]
    have hw : exactFallback inp p = some (UInt64.ofNat (signBit neg)) := by
      rw [hEq, fa_isEmpty hne, if_neg (by simp), if_neg (by omega), if_pos hlt]
    exact kzero hw u dg2 hl2 hpcu (Keeps.trans hk01 (Keeps.mono hku (by simp)))
  · -- the exact rounding
    intro hne hs1 hs2 u dg2 hpcu hku hu21 hu22 hu24 hdg2 _ hpos2 hlen2
    rw [hB]
    have hk0u : Keeps faWs s u := Keeps.trans hk01 (Keeps.mono hku (by simp))
    have hEq2 : exactFallback inp p =
        (bigRound (fbVal (fbTrimmed digs trunc fe).1) (fbTrimmed digs trunc fe).2).map
          (fun bits => UInt64.ofNat (signBit neg + bits)) := by
      rw [hEq, fa_isEmpty hne, if_neg (by simp), if_neg (by omega), if_neg (by omega)]
    refine fa_build hRound base a tb R0 s u _ N D T dg2 _ _ hpcu hk0u hsp halign hu21 hu22 hu24
      ((hk0u.2.2.1 .x7 (by simp)).trans h7) hdg2 (faOk_trimmed trunc fe hok hne) hpos2 hlen2
      hs1 hs2 (by rw [fa_sc0]; split <;> simp) htab ?_ ?_
    · intro bits hb u' sc' N' D' T' hpc' hk' _ hx14
      have hw : exactFallback inp p = some (UInt64.ofNat (signBit neg + bits)) := by
        rw [hEq2, hb]; rfl
      exact kret _ hw u' sc' N' D' T' dg2 hdg2.1 hpc' hk'
        (by rw [hx14, fa_sc0, hsc1, fa_sign_bits neg bits (fa_bigRound_lt _ _ bits hb)])
    · intro hb u' sc' N' D' T' hpc' hk'
      have hw : exactFallback inp p = none := by rw [hEq2, hb]; rfl
      exact kfail hw u' sc' N' D' T' dg2 hdg2.1 hpc' hk'

end SimdJson.Stage2
