import SimdJson.Proofs.NumGeneric.ExpPart
import SimdJson.Proofs.NumGeneric.FracLoop

/-!
# `.Lnum_generic`: from the setup to `.Lng_checks` the code computes `genScan`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input byte digitVal genInt genFrac expDigits genExpPart genChecks
  GenScan genScan isTerminator)

theorem ng_scan {tpc : BitVec 64} {post : State → SepProp → Prop}
    (inp : Input) (base : BitVec 64) (P : SepProp) (buf tb : BitVec 64) (p m d0 : Nat) (root : Bool)
    (hm : m = if byte inp p == 0x2d then 1 else 0)
    (hd0 : d0 = if byte inp p == 0x2d then p + 1 else p)
    (hp : p < inp.bytes.size) (hsz : inp.bytes.size < 2 ^ 31)
    (hnw : buf.toNat + inp.bytes.size < 2 ^ 64)
    (hload : ∀ j, j < inp.bytes.size → SepLoad8 (buf + BitVec.ofNat 64 j) P (byte inp j).toBitVec)
    (hterm : ∀ b, b < 256 → SepLoad8 (tb + 256#64 + BitVec.ofNat 64 b) P
      (BitVec.ofNat 8 (Stage2Tables.terminator b)))
    (h14 : SepLoad64 (tb + 13352#64) P (BitVec.ofNat 64 1000000000000000))
    (s : State) (hpc : s.pc = base + 0x1ec4#64) (hrun : s.status = .Running)
    (h0 : s.readReg64 .x0 = buf) (h9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (h11 : s.readReg64 .x11 = BitVec.ofNat 64 m)
    (h1 : s.readReg64 .x1 = buf + BitVec.ofNat 64 inp.bytes.size)
    (h7 : s.readReg64 .x7 = tb) (h25 : s.readReg64 .x25 = tb + 256#64)
    (h15 : s.readReg64 .x15 = ngFl false root false)
    (kfail : ∀ t, t.pc = base + 0x2160#64 → NgKeeps s t → genScan inp p root = .fail →
      SepWP (stage2WordsProgram base) tpc t P post)
    (kchk : ∀ t (isF : Bool) (sig : Nat) (ovf : Bool) (fe : Int) (cnt : Nat),
      t.pc = base + 0x2088#64 → NgKeeps s t →
      genScan inp p root = genChecks inp d0 isF sig ovf fe cnt →
      t.readReg64 .x20 = buf + BitVec.ofNat 64 d0 → t.readReg64 .x21 = BitVec.ofNat 64 sig →
      t.readReg64 .x22 = BitVec.ofInt 64 fe → t.readReg64 .x23 = BitVec.ofNat 64 cnt →
      t.readReg64 .x15 = ngFl isF root ovf →
      sig < 2 ^ 64 → cnt ≤ 20 → -2 ^ 62 ≤ fe → fe ≤ 2 ^ 62 → d0 < inp.bytes.size →
      SepWP (stage2WordsProgram base) tpc t P post) :
    SepWP (stage2WordsProgram base) tpc s P post := by
  have hd0le : p ≤ d0 ∧ d0 ≤ inp.bytes.size := by rw [hd0]; split <;> omega
  have hpm : p + m = d0 := by rw [hm, hd0]; split <;> rfl
  -- `genScan` with the integer part's result
  have hunf : ∀ X : GenScan, (genInt inp (inp.bytes.size - d0) d0 0 false = (0, 0, false) → False) →
      True := fun _ _ => trivial
  clear hunf
  refine ng_gen_setup base s P buf p m hpc hrun h0 h9 h11 ?_
  intro t1 hpc1 hk1 h191 h201 h211 h221 h231 h141
  rw [hpm] at h191 h201
  have K1 : NgKeeps s t1 := hk1.toG ng_ws
  obtain ⟨gi1, gi2⟩ := ng_genInt_pos inp (inp.bytes.size - d0) d0 0 false
  have gis := ng_genInt_sig_lt inp (inp.bytes.size - d0) d0 0 false (by decide)
  have hgs0 : genScan inp p root =
      (match genInt inp (inp.bytes.size - d0) d0 0 false with
        | (i, sig, ovf) =>
          if i == d0 then GenScan.fail
          else if inp.bytes.size ≤ i then (if !root then .fail else genChecks inp d0 false sig ovf 0 0)
          else
            if byte inp i == 0x2e then
              (match genFrac inp (inp.bytes.size - (i + 1)) (i + 1) sig 0 (ng_cnt0 (i - d0) sig) with
                | (j, sig, fe, cnt) =>
                  if inp.bytes.size ≤ j then
                    (if !root || j == i + 1 then .fail else genChecks inp d0 true sig ovf fe cnt)
                  else if j == i + 1 then .fail
                  else genExpPart inp root d0 true sig ovf fe cnt j)
            else genExpPart inp root d0 false sig ovf 0 (ng_cnt0 (i - d0) sig) i) := by
    unfold genScan
    rw [← hd0]
    rfl
  refine ng_int_loop inp base P buf root hnw hload (inp.bytes.size - d0) d0 0 false t1 (by omega)
    (by decide) hpc1 hk1.run h191 ((hk1.regs .x1 (by simp)).trans h1) h211 h141
    ((hk1.regs .x15 (by simp)).trans h15) ?_
  generalize hgi : genInt inp (inp.bytes.size - d0) d0 0 false = gi at gi1 gi2 gis hgs0
  obtain ⟨j, sig, ovf⟩ := gi
  simp only at gi1 gi2 gis hgs0 ⊢
  intro t2 hk2 h192 h212 h152 hcase
  have K2 : NgKeeps s t2 := K1.trans (hk2.toG ng_ws)
  have h202 : t2.readReg64 .x20 = buf + BitVec.ofNat 64 d0 := (hk2.regs .x20 (by simp)).trans h201
  have h222 : t2.readReg64 .x22 = BitVec.ofInt 64 0 := (hk2.regs .x22 (by simp)).trans h221
  have h232 : t2.readReg64 .x23 = BitVec.ofNat 64 0 := (hk2.regs .x23 (by simp)).trans h231
  rcases hcase with ⟨hjs, hpc2⟩ | ⟨hjs, hnd, h102, hpc2⟩
  · refine ng_int_end_seg base t2 P buf j d0 false root ovf hpc2 hk2.run h152 h192 h202 gi1
      (by omega) ?_ ?_
    · intro t3 hpc3 hk3 hc
      refine kfail t3 hpc3 (K2.trans (hk3.toG ng_ws)) ?_
      rw [hgs0]
      have hle : inp.bytes.size ≤ j := by omega
      rcases hc with hc | hc
      · subst hc; by_cases hjd : j = d0 <;> simp [hjd, hle]
      · simp [hc]
    · intro t3 hpc3 hk3 hr hne
      refine kchk t3 false sig ovf 0 0 hpc3 (K2.trans (hk3.toG ng_ws)) ?_
        ((hk3.regs .x20 (by simp)).trans h202) ((hk3.regs .x21 (by simp)).trans h212)
        ((hk3.regs .x22 (by simp)).trans h222) ((hk3.regs .x23 (by simp)).trans h232)
        ((hk3.regs .x15 (by simp)).trans h152) gis (by omega) (by omega) (by omega) (by omega)
      have hle : inp.bytes.size ≤ j := by omega
      rw [hgs0]; subst hr; simp [hne, hle]
  · have hjlt : ¬ inp.bytes.size ≤ j := by omega
    have hc0 : ng_cnt0 (j - d0) sig ≤ 20 := by
      unfold ng_cnt0; by_cases h19 : 19 < j - d0 <;> by_cases h0 : sig = 0 <;> simp [h19, h0] <;> omega
    refine ng_int_stop_seg base t2 P buf j d0 sig (byte inp j) root ovf hpc2 hk2.run h152 h192 h202
      h212 h102 gi1 (by omega) gis ?_ ?_ ?_
    · intro t3 hpc3 hk3 hjd
      refine kfail t3 hpc3 (K2.trans (hk3.toG ng_ws)) ?_
      rw [hgs0]; simp [hjd]
    · -- a fraction
      intro t3 hpc3 hk3 hne hu h153 h193 h133 h233
      have hb : byte inp j = 0x2e := UInt8.toNat_inj.mp (by simpa using hu)
      have K3 : NgKeeps s t3 := K2.trans (hk3.toG ng_ws)
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ng_genFrac_inv inp (inp.bytes.size - (j + 1)) (j + 1) sig 0
        (ng_cnt0 (j - d0) sig) gis hc0
      generalize hgf : genFrac inp (inp.bytes.size - (j + 1)) (j + 1) sig 0 (ng_cnt0 (j - d0) sig) = gf
        at f1 f2 f3 f4 f5 f6 hgs0
      refine ng_frac_loop inp base P buf hnw hload (inp.bytes.size - (j + 1)) (j + 1) sig 0
        (ng_cnt0 (j - d0) sig) t3 (by omega) gis hc0 hpc3 hk3.run h193
        ((K3.regs .x1 (by simp)).trans h1) ((hk3.regs .x21 (by simp)).trans h212)
        ((hk3.regs .x22 (by simp)).trans h222) h233
        ((hk3.regs .x14 (by simp)).trans ((hk2.regs .x14 (by simp)).trans h141)) ?_
      rw [hgf]
      obtain ⟨j2, sig2, fe2, cnt2⟩ := gf
      simp only at f1 f2 f3 f4 f5 f6 hgs0 ⊢
      intro t4 hk4 h194 h214 h224 h234 hcase'
      have K4 : NgKeeps s t4 := K3.trans (hk4.toG ng_ws)
      have h154 := (hk4.regs .x15 (by simp)).trans h153
      have h134 := (hk4.regs .x13 (by simp)).trans h133
      have h204 := (hk4.regs .x20 (by simp)).trans ((hk3.regs .x20 (by simp)).trans h202)
      rcases hcase' with ⟨hjs2, hpc4⟩ | ⟨hjs2, hnd2, h104, hpc4⟩
      · refine ng_frac_end_seg base t4 P buf j2 (j + 1) true root ovf hpc4 hk4.run h154 h194 h134
          (by omega) (by omega) ?_ ?_
        · intro t5 hpc5 hk5 hc
          refine kfail t5 hpc5 (K4.trans (hk5.toG ng_ws)) ?_
          have hle : inp.bytes.size ≤ j2 := by omega
          rw [hgs0]
          rcases hc with hc | hc
          · subst hc; simp [hne, hjlt, hb, hle]
          · simp [hne, hjlt, hb, hle, hc]
        · intro t5 hpc5 hk5 hr hne2
          have hle : inp.bytes.size ≤ j2 := by omega
          refine kchk t5 true sig2 ovf fe2 cnt2 hpc5 (K4.trans (hk5.toG ng_ws)) ?_
            ((hk5.regs .x20 (by simp)).trans h204) ((hk5.regs .x21 (by simp)).trans h214)
            ((hk5.regs .x22 (by simp)).trans h224) ((hk5.regs .x23 (by simp)).trans h234)
            ((hk5.regs .x15 (by simp)).trans h154) f3 f4 (by omega) (by omega) (by omega)
          rw [hgs0]; subst hr; simp [hne, hjlt, hb, hle, hne2]
      · refine ng_frac_stop_seg base t4 P buf j2 (j + 1) hpc4 hk4.run h194 h134 (by omega) (by omega)
          ?_ ?_
        · intro t5 hpc5 hk5 hc
          refine kfail t5 hpc5 (K4.trans (hk5.toG ng_ws)) ?_
          rw [hgs0]; simp [hne, hjlt, hb, hc]
        · intro t5 hpc5 hk5 hne2
          have K5 : NgKeeps s t5 := K4.trans (hk5.toG ng_ws)
          have hj2 : ¬ inp.bytes.size ≤ j2 := by omega
          refine ng_exp_part inp base P buf tb root hnw hsz hload hterm h14 t5 d0 j2 sig2 cnt2 true ovf
            fe2 hpc5 hk5.run ((hk5.regs .x10 (by simp)).trans h104) ((hk5.regs .x19 (by simp)).trans h194)
            ((K5.regs .x1 (by simp)).trans h1) ((K5.regs .x7 (by simp)).trans h7)
            ((K5.regs .x25 (by simp)).trans h25) ((hk5.regs .x15 (by simp)).trans h154)
            ((hk5.regs .x22 (by simp)).trans h224) hjs2 (by omega) (by omega) ?_ ?_
          · intro t6 hpc6 hk6 he
            refine kfail t6 hpc6 (K5.trans hk6) ?_
            rw [hgs0]; simp [hne, hjlt, hb, hj2, hne2, he]
          · intro t6 isF fe' hpc6 hk6 he h156 h226 hb1 hb2
            refine kchk t6 isF sig2 ovf fe' cnt2 hpc6 (K5.trans (hk6.toG ng_ws)) ?_
              ((hk6.regs .x20 (by simp)).trans ((hk5.regs .x20 (by simp)).trans h204))
              ((hk6.regs .x21 (by simp)).trans ((hk5.regs .x21 (by simp)).trans h214)) h226
              ((hk6.regs .x23 (by simp)).trans ((hk5.regs .x23 (by simp)).trans h234)) h156 f3 f4 hb1 hb2
              (by omega)
            rw [hgs0]; simp [hne, hjlt, hb, hj2, hne2, he]
    · -- no fraction
      intro t3 hpc3 hk3 hne hu h233
      have hb : (byte inp j == 0x2e) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hu; rw [h]; rfl
      have K3 : NgKeeps s t3 := K2.trans (hk3.toG ng_ws)
      refine ng_exp_part inp base P buf tb root hnw hsz hload hterm h14 t3 d0 j sig
        (ng_cnt0 (j - d0) sig) false ovf 0 hpc3 hk3.run ((hk3.regs .x10 (by simp)).trans h102)
        ((hk3.regs .x19 (by simp)).trans h192) ((K3.regs .x1 (by simp)).trans h1)
        ((K3.regs .x7 (by simp)).trans h7) ((K3.regs .x25 (by simp)).trans h25)
        ((hk3.regs .x15 (by simp)).trans h152) ((hk3.regs .x22 (by simp)).trans h222) hjs
        (by omega) (by omega) ?_ ?_
      · intro t4 hpc4 hk4 he
        refine kfail t4 hpc4 (K3.trans hk4) ?_
        rw [hgs0]; simp [hne, hjlt, hb, he]
      · intro t4 isF fe' hpc4 hk4 he h154 h224 hb1 hb2
        refine kchk t4 isF sig ovf fe' (ng_cnt0 (j - d0) sig) hpc4 (K3.trans (hk4.toG ng_ws)) ?_
          ((hk4.regs .x20 (by simp)).trans ((hk3.regs .x20 (by simp)).trans h202))
          ((hk4.regs .x21 (by simp)).trans ((hk3.regs .x21 (by simp)).trans h212)) h224
          ((hk4.regs .x23 (by simp)).trans h233) h154 gis hc0 hb1 hb2 (by omega)
        rw [hgs0]; simp [hne, hjlt, hb, he]

end SimdJson.Stage2
