import SimdJson.Proofs.NumGeneric.Scan
import SimdJson.Proofs.NumGeneric.Paths
import SimdJson.Proofs.NumRoutines.ElTable
import SimdJson.Proofs.Stage2ArrLit

/-!
# `.Lnum_generic` meets `GenericRoutineStatement`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords genericNumber genScan
  genChecks GenScan elSlow exactFallback signBit)

theorem ng_body {s t0 t : State} {ws : List Reg} {a : BitVec 64} (hk : NgK ws t0 t)
    (hsp0 : t0.sp = a) (hregs0 : ∀ r : Reg, r ≠ .sp → t0.readReg64 r = s.readReg64 r)
    (hv0 : ∀ i, t0.readVReg128 i = s.readVReg128 i) :
    t.status = .Running ∧ t.sp = a ∧
      (∀ r : Reg, r ∉ ws → r ≠ .sp → t.readReg64 r = s.readReg64 r) ∧
      (∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :=
  ⟨hk.run, hk.sp.trans hsp0, fun r hr hs => (hk.regs r hr).trans (hregs0 r hs),
    fun i hi => (hk.vregs i hi).trans (hv0 i)⟩

theorem NgKeeps.toK {s t : State} (h : NgKeeps s t) : NgK ng_genWs s t :=
  ⟨h.run, h.sp, h.regs, h.vregs⟩

theorem ng_load14 (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    SepLoad64 (c.tables + 13352#64) (LiveMemory base c entry d) (BitVec.ofNat 64 1000000000000000) := by
  refine load_table_word base c entry d 13352 (10 ^ 15) (by simp [Stage2Tables.size]) ?_
  intro k hk
  have h1 : (13352 + k - 13232) / 8 = 15 := by omega
  have h2 : (13352 + k - 13232) % 8 = k := by omega
  simp only [Stage2Tables.byteAt, show ¬ 13352 + k < 256 by omega, show ¬ 13352 + k < 512 by omega,
    show ¬ 13352 + k < 768 by omega, show ¬ 13352 + k < 1024 by omega,
    show ¬ 13352 + k < 1152 by omega, show ¬ 13352 + k < 1184 by omega,
    show ¬ 13352 + k < 2720 by omega, show ¬ 13352 + k < 13136 by omega,
    show ¬ 13352 + k < 13232 by omega, show 13352 + k < 13392 by omega, if_false, if_true, h1, h2]

theorem ng_generic_proof (hEl : ElRoutineStatement) (hFb : FallbackRoutineStatement) :
    GenericRoutineStatement := by
  intro base c entry cont σ d s r p root hwf hcont hinv hpc hroom hp hx9 hx11 hx15 hret
  have hrun : s.status = .Running := by simpa using hinv.running
  have hx0 : s.readReg64 .x0 = c.buf := by simpa using hinv.x0
  have hx1 : s.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size := by simpa using hinv.x1
  have hx7 : s.readReg64 .x7 = c.tables := by simpa using hinv.x7
  have hx25 : s.readReg64 .x25 = c.tables + 256#64 := by simpa using hinv.x25
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by simpa using hinv.x4
  have hsps : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  have hL := hinv.sized.low
  have hok := hinv.ok
  have hcap : σ.tape.size + 1 < c.tapeCap := by
    have := hwf.tape_has_room; have := hok.k_le; have := hok.k_pos
    have : σ.k ≤ c.indices.size := hok.k_le
    omega
  have hnw : c.buf.toNat + (inputOf c.input).bytes.size < 2 ^ 64 := by
    have := hwf.input_no_wrap; show c.buf.toNat + c.input.size < 2 ^ 64; omega
  have hsz : (inputOf c.input).bytes.size < 2 ^ 31 := hwf.size_lt_2GiB
  obtain ⟨w0, w1, w2, w3, w4, w5, hw⟩ := ng_lowWith_exists d.low hL
  have e : ({ d with low := ng_lowWith d.low w0 w1 w2 w3 w4 w5 } : Data) = d := by rw [← hw]
  unfold Run
  show SepWP (stage2WordsProgram base) _ _ _ _
  rw [← e, ng_live_cells base c entry d d.low hL]
  refine ng_gen_prologue base s (entry.sp - 432#64 - 64#64) w0 w1 w2 w3 w4 w5 _ hpc hrun
    (by rw [hsps, ng_sp_eq]) (ng_align _ hinv.sp_aligned) ?_
  intro t0 hpc0 hrun0 hsp0 hregs0 hv0
  rw [← ng_live_cells base c entry d d.low hL]
  change SepWP _ _ t0 (LiveMemory base c entry (ng_dW d s)) _
  have hload : ∀ j, j < (inputOf c.input).bytes.size →
      SepLoad8 (c.buf + BitVec.ofNat 64 j) (LiveMemory base c entry (ng_dW d s))
        (byte (inputOf c.input) j).toBitVec := fun j hj => load_input base c entry _ j hj
  have hterm := fun b hb => load_term base c entry (ng_dW d s) b hb
  have hfail : ∀ t, t.pc = base + 0x2160#64 → NgK ng_genWs t0 t →
      genericNumber (inputOf c.input) p root = none →
      SepWP (stage2WordsProgram base) (returnAddress entry) t
        (LiveMemory base c entry (ng_dW d s)) (FinalPost c entry r) := by
    intro t hpct hk hg
    have hr : r = none := by have h := hret; rw [hg] at h; exact h
    subst hr
    obtain ⟨b1, b2, b3, b4⟩ := ng_body hk hsp0 hregs0 hv0
    exact ng_fail_path hinv hpct b1 b2 b3 b4
  refine ng_scan (inputOf c.input) base _ c.buf c.tables p
    (if byte (inputOf c.input) p == 0x2d then 1 else 0)
    (if byte (inputOf c.input) p == 0x2d then p + 1 else p) root rfl rfl hp hsz hnw hload hterm
    (ng_load14 base c entry _) t0 hpc0 hrun0 ((hregs0 .x0 (by simp)).trans hx0)
    ((hregs0 .x9 (by simp)).trans hx9) (by rw [hregs0 .x11 (by simp), hx11]; split <;> rfl)
    ((hregs0 .x1 (by simp)).trans hx1) ((hregs0 .x7 (by simp)).trans hx7)
    ((hregs0 .x25 (by simp)).trans hx25) (by rw [hregs0 .x15 (by simp), hx15]; cases root <;> rfl)
    ?_ ?_
  · intro t hpct K hgs
    exact hfail t hpct K.toK (by simp [genericNumber, hgs])
  · intro t isF sig ovf fe cnt hpct K hgs h20 h21 h22 h23 h15 hsig hcnt hfe1 hfe2 hd0
    generalize (if byte (inputOf c.input) p == 0x2d then p + 1 else p) = d0 at hgs h20 hd0
    have K0 := K.toK
    -- the two tape words, then `.Lng_ret`
    have ha : c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) =
        c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64 := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hstore : ∀ (dn : DomNumber) (t' : State),
        genericNumber (inputOf c.input) p root = some dn → t'.pc = base + 0x214c#64 →
        NgK [.x4, .x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23] t0 t' →
        t'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 16#64 →
        SepWP (stage2WordsProgram base) (returnAddress entry) t'
          (((c.tape + BitVec.ofNat 64 (8 * σ.tape.size)) ↦₆₄ (numberWords dn).1.toBitVec) ∗
            ((c.tape + BitVec.ofNat 64 (8 * σ.tape.size) + 8#64) ↦₆₄ (numberWords dn).2.toBitVec) ∗
            LiveTape2Rest base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1))
          (FinalPost c entry r) := by
      intro dn t' hg hpc' hk' h4'
      rw [hg] at hret
      obtain ⟨b1, b2, b3, b4⟩ := ng_body hk' hsp0 hregs0 hv0
      rw [← ha]
      refine ng_push_path dn hinv hcont hroom hcap hret hpc' b1 b2 b3 b4 ?_
      rw [h4', BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have hx4t : ∀ t' : State, NgK [.x10, .x11, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23]
        t0 t' → t'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) :=
      fun t' hk' => (hk'.regs .x4 (by simp)).trans ((hregs0 .x4 (by simp)).trans hx4)
    refine ng_chk_seg base t _ c.buf (inputOf c.input).bytes.size d0 (byte (inputOf c.input) d0)
      (byte (inputOf c.input) (d0 + 1)) hpct K.run h20
      ((K.regs .x1 (by simp)).trans ((hregs0 .x1 (by simp)).trans hx1)) hd0 hnw (hload d0 hd0)
      (fun h => hload _ h) ?_ ?_
    · intro t1 hpc1 hk1 hlz
      refine hfail t1 hpc1 (K0.trans (hk1.mono (by simp))) ?_
      simp [genericNumber, hgs, genChecks, hlz]
    · intro t1 hpc1 hk1 hlz
      have hgc : genScan (inputOf c.input) p root =
          (if isF then GenScan.float sig fe cnt else GenScan.int sig ovf) := by
        rw [hgs]; simp only [genChecks, hlz, Bool.false_eq_true, ite_false]
      have K1 := K0.trans (hk1.mono (by simp))
      have hx11t : ∀ t' : State, NgK ng_genWs t0 t' →
          t'.readReg64 .x11 = (if byte (inputOf c.input) p == 0x2d then 1#64 else 0#64) :=
        fun t' hk' => (hk'.regs .x11 (by simp)).trans ((hregs0 .x11 (by simp)).trans hx11)
      refine ng_kind_seg base t1 _ isF root ovf (byte (inputOf c.input) p == 0x2d) hpc1 hk1.run
        ((hk1.regs .x15 (by simp)).trans h15) (hx11t t1 K1) ?_ ?_ ?_ ?_
      · -- a float
        intro t2 hpc2 hk2 hf
        subst hf
        have K2 := K1.trans (hk2.mono (by simp))
        have h212 := (hk2.regs .x21 (by simp)).trans ((hk1.regs .x21 (by simp)).trans h21)
        have h222 := (hk2.regs .x22 (by simp)).trans ((hk1.regs .x22 (by simp)).trans h22)
        have h232 := (hk2.regs .x23 (by simp)).trans ((hk1.regs .x23 (by simp)).trans h23)
        refine ng_float_seg base t2 _ sig cnt fe hpc2 hk2.run h212 h222 h232 hsig hcnt (by omega)
          (by omega) ?_ ?_ ?_ ?_
        · intro t3 hpc3 hk3 hc
          have hg : genericNumber (inputOf c.input) p root =
              (exactFallback (inputOf c.input) p).map .double := by
            simp [genericNumber, hgc, hc]
          rw [hg, Option.map_map] at hret
          obtain ⟨b1, b2, b3, b4⟩ := ng_body (K2.trans (hk3.mono (by simp))) hsp0 hregs0 hv0
          exact ng_fb_path hFb hwf hcont hinv hroom hp hx9 hret hpc3 b1 b2 b3 b4
        · intro t3 hpc3 hk3 hc hz
          have hg : genericNumber (inputOf c.input) p root =
              some (.double (UInt64.ofNat (signBit (byte (inputOf c.input) p == 0x2d)))) := by
            rcases hz with hz | hz
            · subst hz; simp [genericNumber, hgc, show ¬ 19 < cnt by omega]
            · by_cases h0 : sig = 0
              · subst h0; simp [genericNumber, hgc, show ¬ 19 < cnt by omega]
              · simp [genericNumber, hgc, show ¬ 19 < cnt by omega, h0, hz]
          have K3 := K2.trans (hk3.mono (by simp))
          rw [live_tape2_split base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1) (by omega)
            hcap, ha]
          refine ng_zero_store base t3 _ _ _ _ _ hpc3 hk3.run (hx4t t3 (K3.mono (by simp)))
            (hx11t t3 K3) ?_
          intro t4 hpc4 hk4 h44
          exact hstore _ t4 hg hpc4 ((K3.mono (by simp)).trans (hk4.mono (by simp))) h44
        · intro t3 hpc3 hk3 hc h0 hl hg
          refine hfail t3 hpc3 (K2.trans (hk3.mono (by simp))) ?_
          simp [genericNumber, hgc, show ¬ 19 < cnt by omega, h0, hl, hg]
        · intro t3 hpc3 hk3 hc h0 hl hg h143 h103
          have hgn : genericNumber (inputOf c.input) p root =
              (elSlow (inputOf c.input) p (byte (inputOf c.input) p == 0x2d) sig fe).map .double := by
            simp [genericNumber, hgc, show ¬ 19 < cnt by omega, h0, hl, hg]
          rw [hgn, Option.map_map] at hret
          have K3 := K2.trans (hk3.mono (by simp))
          obtain ⟨b1, b2, b3, b4⟩ := ng_body K3 hsp0 hregs0 hv0
          exact ng_el_path hEl hwf hcont hinv hroom hp hx9 hx11 hret hpc3 b1 b2 b3 b4 hsig h143
            (by omega) (by omega) h103
      · -- integer overflow
        intro t2 hpc2 hk2 hf ho
        refine hfail t2 hpc2 (K1.trans (hk2.mono (by simp))) ?_
        subst hf; subst ho; simp [genericNumber, hgc]
      · -- a negative integer
        intro t2 hpc2 hk2 hf ho hn
        subst hf; subst ho
        have K2 := K1.trans (hk2.mono (by simp))
        have h212 := (hk2.regs .x21 (by simp)).trans ((hk1.regs .x21 (by simp)).trans h21)
        rw [live_tape2_split base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1) (by omega)
          hcap, ha]
        refine ng_neg_store base t2 _ _ _ _ sig hpc2 hk2.run (hx4t t2 (K2.mono (by simp))) h212 hsig
          ?_ ?_
        · intro t3 hpc3 hk3 hb
          rw [← ha, ← live_tape2_split base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1)
            (by omega) hcap]
          refine hfail t3 hpc3 (K2.trans (hk3.mono (by simp))) ?_
          simp [genericNumber, hgc, hn, hb]
        · intro t3 hpc3 hk3 h43 hb
          refine hstore _ t3 ?_ hpc3 ((K2.mono (by simp)).trans (hk3.mono (by simp))) h43
          simp [genericNumber, hgc, hn, show ¬ 2 ^ 63 < sig by omega]
      · -- a non-negative integer
        intro t2 hpc2 hk2 hf ho hn
        subst hf; subst ho
        have K2 := K1.trans (hk2.mono (by simp))
        have h212 := (hk2.regs .x21 (by simp)).trans ((hk1.regs .x21 (by simp)).trans h21)
        rw [live_tape2_split base c entry (ng_dW d s) σ.tape.size (σ.tape.size + 1) (by omega)
          hcap, ha]
        refine ng_pos_store base t2 _ _ _ _ sig hpc2 hk2.run (hx4t t2 (K2.mono (by simp))) h212 hsig ?_
        intro t3 hpc3 hk3 h43
        refine hstore _ t3 ?_ hpc3 ((K2.mono (by simp)).trans (hk3.mono (by simp))) h43
        simp [genericNumber, hgc, hn]

end SimdJson.Stage2
