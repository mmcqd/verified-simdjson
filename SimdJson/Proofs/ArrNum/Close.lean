import SimdJson.Proofs.ArrNum.After

/-!
# The array number handler: `]` after the number

* `an_close_limit`: `.Larr_close` entered with the index cursor one past the end (the `]` was
  read from the padding, so there is no index entry left): it writes its two tape words and
  `.Lscope_end`'s `cmp x2, x3; b.hi .Lfail` rejects.
* `an_after_close`: the site `add x2, x2, #4; b .Larr_close` after the number, its byte being `]`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue isStructural index_facts)
open SimdJson.Stage2.NumMant (numRd numRd_lt)
open SimdJson.Proofs.Stage2Prog

set_option maxHeartbeats 4000000 in
/-- **`.Larr_close` past the last index entry fails.** -/
theorem an_close_limit (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (t0 t : State) (hwf : c.WellFormed)
    (hinv : Inv base c entry .arrCont σ d t0) (hk : σ.k = c.indices.size)
    (hpc : t.pc = base + Stage2Labels.arr_close) (hrun : t.status = .Running) (hsp : t.sp = t0.sp)
    (hregs : ∀ r : Reg, r ≠ .x2 → t.readReg64 r = t0.readReg64 r)
    (hv : ∀ i, t.readVReg128 i = t0.readVReg128 i)
    (hx2 : t.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1))) :
    Run base c entry none t (LiveMemory base c entry d) := by
  have halign := hinv.sp_aligned
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hm : σ.tape.size < c.tapeCap := by omega
  have hch := hok.chain (by simp)
  have hsl := hch.lt
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1))) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h3 : t.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) :=
    (hregs .x3 (by simp)).trans hinv.x3
  have h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) :=
    (hregs .x4 (by simp)).trans hinv.x4
  have h16 : t.readReg64 .x16 = c.tape + BitVec.ofNat 64 (8 * σ.scope) :=
    (hregs .x16 (by simp)).trans hinv.x16
  have h17 : t.readReg64 .x17 = c.tape := (hregs .x17 (by simp)).trans hinv.x17
  have h29 : t.readReg64 .x29 = BitVec.ofNat 64 σ.count := (hregs .x29 (by simp)).trans hinv.x29
  have h18 : t.readReg64 .x18 = entry.readReg64 .x18 := (hregs .x18 (by simp)).trans hinv.x18
  have hsp' : t.sp = entry.sp - 432#64 := hsp.trans hinv.sp
  have hpc' : t.pc = base + 0xa28#64 := by rw [hpc]
  have hf0 := stage2_fetch base stage2_decode_0xa28
  have hf1 := stage2_fetch base stage2_decode_0xa2c
  have hf2 := stage2_fetch base stage2_decode_0xa30
  have hf3 := stage2_fetch base stage2_decode_0xa34
  have hf4 := stage2_fetch base stage2_decode_0xa38
  have hf5 := stage2_fetch base stage2_decode_0xa3c
  have hf6 := stage2_fetch base stage2_decode_0xa40
  have hf7 := stage2_fetch base stage2_decode_0xa44
  have hf8 := stage2_fetch base stage2_decode_0xa48
  have hf9 := stage2_fetch base stage2_decode_0xa4c
  have hf10 := stage2_fetch base stage2_decode_0xa50
  have hf11 := stage2_fetch base stage2_decode_0xa54
  have hf12 := stage2_fetch base stage2_decode_0xa58
  have hf13 := stage2_fetch base stage2_decode_0xa5c
  have hf14 := stage2_fetch base stage2_decode_0xa60
  have hf15 := stage2_fetch base stage2_decode_0xa64
  have hf16 := stage2_fetch base stage2_decode_0xa68
  have hf17 := stage2_fetch base stage2_decode_0xa6c
  have hf18 := stage2_fetch base stage2_decode_0xa70
  have hf19 := stage2_fetch base stage2_decode_0xa74
  clear hpc
  unfold Run
  rw [live_tape2_split base c entry d σ.scope σ.tape.size hsl hm]
  sym_block
  rw [live_tape2_join base c entry d σ.scope σ.tape.size hsl hm]
  exact fail_exit base c entry _ _ (by simp) (by simp [hrun]) (by simp [hsp']) halign
    (by simp [h18]) (fun i h1 h2 => by simp [hv, hinv.vregs i h1 h2])
    ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩

/-- **`]` after the number** (`add x2, x2, #4; b .Larr_close` at `base + k`): the model goes on to
    `.arrClose` without reading the `]`'s index entry, which the code skips; or, when the `]` was
    padding, both fail. -/
theorem an_after_close (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (t : State) (r : Option (Array UInt64 × Array UInt8)) (k o : BitVec 64) (p : Nat)
    (dn : DomNumber) (q : Nat) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p ∈ [1, 8])
    (hpc : t.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 4#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.b o))
    (ho : base + (k + 4#64) + o = base + Stage2Labels.arr_close)
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d t)
    (hnext : AnNext c σ p dn q) (hq : numRd c q = 0x5d)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p) σ)) :
    Run base c entry r t (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  have hnowrap := hwf.idx_no_wrap
  have hrun : t.status = .Running := by simpa using hinv.running
  have h2 : t.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k) := by
    have := hinv.x2; simp only [Arm64.State.readReg64_setPC] at this; exact this
  rw [an_step _ _ _ hcls] at hres hcont
  have hk' : (pushNumber σ dn).k = σ.k := rfl
  have hkn : σ.k ≤ c.indices.size := hinv.ok.k_le
  have hx2' : c.idx + BitVec.ofNat 64 (4 * σ.k) + 4#64 =
      c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  unfold Run
  wp_step
  refine step_b (by simp [BitVec.add_assoc]) (by simp [hrun]) hf1 ?_
  rw [ho]
  rcases hnext with ⟨hv, hqn, hidx⟩ | ⟨hv, hk⟩
  · rw [hv] at hres hcont
    have hb : byte (inputOf c.input) q = 0x5d := by rw [← numRd_lt c hqn]; exact hq
    obtain ⟨hlt, hiq⟩ := hidx (by rw [hb]; rfl)
    have e : c.indices[(pushNumber σ dn).k]'hlt = c.indices[σ.k]'hlt := rfl
    have hstep : step (inputOf c.input) .arrCont (pushNumber σ dn) =
        .next .arrClose { pushNumber σ dn with k := σ.k + 1 } := by
      simp only [step, next_some (c := c) (σ := pushNumber σ dn) hlt, e, hiq, hb]
      rfl
    have hok := hinv.ok
    have hroom := hok.tape_room
    have hstr := hok.str_room
    simp only [pendingWords, pendingStrBytes] at hroom hstr
    have hk1 := hok.k_pos
    have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
    have hok' : StateOk c (inputOf c.input) .arrClose { pushNumber σ dn with k := σ.k + 1 } := by
      refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
        by simp only [pendingWords]; show (pushNumber σ dn).tape.size + 1 ≤ 2 * (σ.k + 1) + 1; omega,
        hok.tape_pos, hok.scope_lt,
        by show (pushNumber σ dn).count ≤ σ.k + 1; have := hok.count_le; omega, ?_, hok.bs_le,
        bs_first_of hok _ (by show (pushNumber σ dn).k ≤ σ.k + 1; omega)
          (by show σ.k + 1 ≤ c.indices.size; omega),
        fun p hp => by simp at hp,
        fun _ => (hok.chain (by simp)).mono_k (by show (pushNumber σ dn).k ≤ σ.k + 1; omega),
        fun _ => hok.root_open (by simp)⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel]
      show (pushNumber σ dn).str.size + 0 ≤ 3 * ((inputOf c.input).idx.getD σ.k 0 + 1)
      rw [hk'] at hstr
      omega
    refine hcont _ _ _ _ (Reach.later (by rw [hstep]; exact Reach.here _ _)) ?_
    refine inv_transfer hinv hok' (by simp [ctlPC]) (by simp [hrun]) (by simp) ?_
      (fun i => by simp only [State.readVReg128_setPC, State.readVReg128_writeReg64])
      (by regs_simp [h2, hx2']) (by regs_simp []; have := hinv.x29; simp only [Arm64.State.readReg64_setPC] at this; exact this) (fun p hp => by simp at hp)
      rfl rfl rfl rfl rfl
    intro r hr
    have h2r : r ≠ .x2 := by intro h; apply hr; simp [h]
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2r]
  · rw [hv] at hres
    rw [result_fail hres]
    refine an_close_limit base c entry (pushNumber σ dn) d _ _ hwf hinv (by rw [hk']; exact hk)
      (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) ?_
    · intro r hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr]
    · regs_simp [h2, hx2']
      rw [hk]

end SimdJson.Stage2
