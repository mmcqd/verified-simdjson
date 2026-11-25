import SimdJson.Proofs.StringFin.Esc

/-!
# `.Lstring_slow`, escape path: from `0x19ec` to the return

The continuation `hesc` of `string_slow_entry`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts stringAt pushString firstBackslash
  slowString unescape SlowStringCorrectStatement SlowStringBoundedStatement)
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Proofs.NeonSteps (lane8)

set_option maxHeartbeats 2000000 in
theorem sf_esc (hDec : SlowStringCorrectStatement) (hBnd : SlowStringBoundedStatement)
    (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hwf : c.WellFormed) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hquote : byte (inputOf c.input) p = 0x22)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx11 : s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat)
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30) (stringAt (inputOf c.input) σ p))
    (hk : σ.k < c.indices.size) (hbq : σ.bs < c.indices[σ.k])
    (s' : State) (hpc' : s'.pc = base + 0x19ec#64) (hK : Keeps [] s s') :
    Run base c entry r s' (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hsz := hwf.size_lt_2GiB
  have hnw := hwf.input_no_wrap
  have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 σ.k hk
  have hpq : p < c.indices[σ.k] := by
    have h1 := hok.k_pos
    rw [← hp]
    have := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
    rw [idx_getD_eq c hk] at this
    exact this
  have hq' : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
    rw [idxFinal_toNat c hwf σ.k (by omega), if_pos hk]; simp [Array.getD, hk]
  have hnb : ∀ i, p ≤ i → i < σ.bs → byte (inputOf c.input) i ≠ 0x5c :=
    fun i h1 h2 => hok.bs_first i (by rw [hp]; exact h1) h2
  have hR : ∀ r : Reg, r ≠ .x2 → s'.readReg64 r = ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
      (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r h
    rw [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h]
    exact hK.2.2.1 r (by simp)
  have hRv : ∀ i : BitVec 5, s'.readVReg128 i = ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
      (ctlPC base (inputOf c.input) cont)).readVReg128 i := by
    intro i
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64]
    exact hK.2.2.2 i
  have hx8 : s'.readReg64 .x8 = BitVec.ofNat 64 σ.bs := by
    have h8 := hinv.x8
    rw [← hR .x8 (by decide)] at h8
    rcases h8 with ⟨_, h⟩ | ⟨h, _⟩
    · apply BitVec.eq_of_toNat_eq; rw [h]; simp; omega
    · omega
  have hsp : s'.sp = entry.sp - 432#64 := by
    rw [hK.2.1]; have := hinv.sp; simpa using this
  have hS1 : p + 1 ≤ σ.bs → stringAt (inputOf c.input) σ p =
      match unescape ((inputOf c.input).bytes.extract (p + 1) (inputOf c.input).idx[σ.k]).toList with
      | none => none
      | some (out, cf) => some (pushString { σ with k := σ.k + 1 } out cf
          (firstBackslash (inputOf c.input) (inputOf c.input).idx[σ.k])) :=
    fun h => sf_stringAt _ σ p hk hbq h
  have hS0 : σ.bs < p + 1 → stringAt (inputOf c.input) σ p = none :=
    fun h => sf_stringAt_fail _ σ p hk hbq h
  have hmodel := fun h : p + 1 ≤ σ.bs =>
    sf_model hDec hBnd c hwf σ.k p σ.bs c.indices[σ.k] hok.k_pos hk hp rfl hquote (by omega) hbq hnb
  have hfail_regs : ∀ S' : State, Keeps [.x11, .x12, .x14, .x15] s' S' →
      S'.readReg64 .x18 = entry.readReg64 .x18 ∧
      ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → S'.readVReg128 i = entry.readVReg128 i := by
    intro S' hKS
    refine ⟨?_, fun i h1 h2 => ?_⟩
    · rw [hKS.2.2.1 _ (by simp), hR .x18 (by decide)]; exact hinv.x18
    · rw [hKS.2.2.2, hRv]; exact hinv.vregs i h1 h2
  generalize hQ : c.indices[σ.k] = q at *
  unfold Run
  refine sf_head_steps base c entry d s' p q σ.bs hpc' hK.1 hsp hinv.sp_aligned
    ((hR .x0 (by decide)).trans hinv.x0) (by rw [hK.2.2.1 _ (by simp)]; exact hx9)
    (by rw [hK.2.2.1 _ (by simp), hx11, hq']) hx8 (by omega) (by omega) ?_ ?_
  · intro hlt S' hpcS hKS
    have hrn : r = none := by
      have := hret; rw [hS0 hlt] at this; exact this
    subst hrn
    obtain ⟨h18, hv⟩ := hfail_regs S' hKS
    exact fail_exit base c entry _ S' hpcS hKS.1 (by rw [hKS.2.1, hsp]) hinv.sp_aligned h18 hv
      (by have := hinv.sized; exact ⟨this.str, this.low, this.gapA, this.gapB⟩)
  · intro hge S1 hpc1 hK1 h10 h11 h12 h14
    obtain ⟨hdec, hbnd, hquo⟩ := hmodel hge
    have hk1 : ∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x14, .x15] → S1.readReg64 r = s'.readReg64 r :=
      hK1.2.2.1
    refine sl_find base c entry _ S1 σ.bs hpc1 hK1.1 h10
      (by rw [hk1 _ (by simp), hR .x0 (by decide)]; exact hinv.x0)
      (by rw [hk1 _ (by simp), hR .x1 (by decide)]; exact hinv.x1)
      (by rw [hk1 _ (by simp), hR .x6 (by decide)]; exact hinv.x6) (by omega) hsz ?_
    intro S2 hpc2 hK2 hfound
    let X : sl_Ctx :=
      { base := base, c := c, entry := entry, r := r, Sref := s', σstr := σ.str, T0 := d.tape,
        sp0 := s'.readReg64 .x2, sp1 := s'.readReg64 .x3, ctrl0 := σ.ctrl, p := p, q := q,
        R := slowString (inputOf c.input) (numRd c) p q σ.bs }
    have hQ' : (inputOf c.input).idx[σ.k]'hk = q := hQ
    have hsome : ∀ out cf b (S : State) (D : Data), X.R = some (out, cf, b) → sl_DoneInv X S D out cf b →
        Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
      intro out cf b S D hRs H
      have hRs' : slowString (inputOf c.input) (numRd c) p q σ.bs = some (out, cf, b) := hRs
      rw [hdec] at hRs'
      cases hU : unescape ((inputOf c.input).bytes.extract (p + 1) q).toList with
      | none => rw [hU] at hRs'; simp at hRs'
      | some oc =>
        obtain ⟨o, cf'⟩ := oc
        rw [hU] at hRs'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hRs'
        obtain ⟨rfl, rfl, hb⟩ := hRs'
        have hret' := hret
        rw [hS1 hge, hQ', hU] at hret'
        simp only [hb] at hret'
        exact sf_exit X cont σ d s hwf hcont hinv hk hQ hp hroom rfl rfl rfl
          ((hK.2.2.1 .x2 (by simp)).trans hx2) (hK.2.2.1 .x3 (by simp)) hK o cf' b hb.symm hret' S D H
    have hnone : X.R = none → X.r = none := by
      intro hRn
      have h1 : slowString (inputOf c.input) (numRd c) p q σ.bs = none := hRn
      rw [hdec] at h1
      have hU : unescape ((inputOf c.input).bytes.extract (p + 1) q).toList = none := by
        cases h : unescape ((inputOf c.input).bytes.extract (p + 1) q).toList with
        | none => rfl
        | some _ => rw [h] at h1; simp at h1
      have hret' := hret
      rw [hS1 hge, hQ', hU] at hret'
      exact hret'
    have hX : sl_Ok X := sl_Ok.mk (X := X) hwf ((hR .x0 (by decide)).trans hinv.x0)
      ((hR .x1 (by decide)).trans hinv.x1) ((hR .x5 (by decide)).trans hinv.x5)
      ((hR .x6 (by decide)).trans hinv.x6) ((hR .x7 (by decide)).trans hinv.x7) hsp hinv.sp_aligned
      ((hR .x18 (by decide)).trans hinv.x18)
      (fun i h1 h2 => (hRv i).trans (hinv.vregs i h1 h2)) hpq hqs hroom hsome hnone
    have hmem : sl_Mem c σ.str [] d.tape (s'.readReg64 .x2) (s'.readReg64 .x3)
        (sf_spillD d (s'.readReg64 .x2) (s'.readReg64 .x3)) := by
      refine ⟨by have := hinv.sized; exact ⟨this.str, this.low, this.gapA, this.gapB⟩, rfl,
        by simp [sf_spillD], by simp [sf_spillD], fun j hj => ?_, fun t ht => by simp at ht⟩
      show d.str.getD j 0#8 = _
      rw [List.getD_eq_getElem?_getD, hinv.str j hj]
      rfl
    have hseg := sf_seg_start X σ.str S1 S2 _ (firstBackslash (inputOf c.input) σ.bs) rfl hpc2
      (sl_kv_k (X := X) (sl_kv_refl hK.1) hK1
        (by intro r hr; simp at hr; rcases hr with h | h | h | h | h <;> subst h <;> simp))
      hK2 hfound h11 h12 (by rw [h14, hR .x5 (by decide)]; exact congrArg (· + 4#64) hinv.x5)
      (by
        rw [hK1.2.2.2, hRv]; unfold Low; exact hinv.v25.symm)
      hmem (Nat.le_trans hge (sl_fb_ge c σ.bs (by omega))) hpq hqs hquo hbnd rfl
    exact (sl_loop X hX _).1 S2 _ (p + 1) _ [] false hseg

end SimdJson.Stage2
