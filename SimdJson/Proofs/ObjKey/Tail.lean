import SimdJson.Proofs.ObjKey.Decodes

/-!
# Stage 2 objects: after a member key's string

`OBJ_KEY slow, back` is `STRING slow; back: NEXT; cmp w10, #0x3a; b.ne .Lfail; NEXT;
cmp w10, #0x22; b.eq .Lo_str; DISPATCH_OBJ`. This file proves the part from `back` (site-generic):
`ok_key_tail_spec`. `ok_keyRest` is what the model's `key` does after the key string.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- The object side of `sentinel_open_fail`: a sentinel (`[` or `{`) dispatched as a member value
    goes to `.Lo_lb` / `.Lo_lc`, whose `cmp x2, x3; b.hi .Lfail` rejects it. -/
theorem ok_sentinel_open_fail (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (b : UInt8) (m : Nat) (hwf : c.WellFormed)
    (hb : b = 0x5b ∨ b = 0x7b)
    (hpc : s.pc = base + objHandler (Stage2Tables.valueClass b.toNat)) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (h18 : s.readReg64 .x18 = entry.readReg64 .x18)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i)
    (hd : d.WellSized c)
    (h2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * m))
    (h3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size))
    (hm : c.indices.size < m) (hm8 : m ≤ c.indices.size + 8) :
    Run base c entry none s (LiveMemory base c entry d) := by
  have hnowrap := hwf.idx_no_wrap
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * m)) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Run
  rcases hb with hb0 | hb0
  · have hf0' := stage2_fetch base stage2_decode_0x1ac
    have hf1' := stage2_fetch base stage2_decode_0x1b0
    rw [hb0] at hpc
    simp [objHandler, Stage2Tables.valueClass] at hpc
    sym_block
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp])
      halign (by simp [h18]) (fun i h1 h2 => by simp [hv i h1 h2]) hd
  · have hf0' := stage2_fetch base objkey_decode_0xad0
    have hf1' := stage2_fetch base objkey_decode_0xad4
    rw [hb0] at hpc
    simp [objHandler, Stage2Tables.valueClass] at hpc
    sym_block
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp])
      halign (by simp [h18]) (fun i h1 h2 => by simp [hv i h1 h2]) hd

/-- What the model's `key` does once the key string is appended: `:` and the value's first
    index entry. -/
def ok_keyRest (inp : Input) (s : S) : Outcome :=
  match SimdJson.Model.Stage2.next inp s with
  | none => .fail
  | some (_, b, s) =>
    if b != 0x3a then .fail
    else
      match SimdJson.Model.Stage2.next inp s with
      | none => .fail
      | some (p, _, s) => .next (.objValue p) s

theorem ok_key_eq (inp : Input) (σ : S) (p : Nat) :
    SimdJson.Model.Stage2.key inp σ p =
      match stringAt inp σ p with
      | none => .fail
      | some s => ok_keyRest inp s := rfl

/-- `Inv` at the member value after a key: two more index entries consumed (`:` and the value's
    first entry `p' = idx[σ.k + 1]`); only `x2`, `x9 .. x12` and the flags changed. -/
theorem ok_value_inv {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State}
    (hinv : Inv base c entry .objCont σ d (s.setPC (ctlPC base (inputOf c.input) .objCont)))
    (hlt2 : σ.k + 1 < c.indices.size)
    (hpc' : s'.pc = ctlPC base (inputOf c.input) (.objValue c.indices[σ.k + 1]))
    (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x11, .x12] → s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hx2 : s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1 + 1)))
    (hx9 : s'.readReg64 .x9 = BitVec.ofNat 64 c.indices[σ.k + 1])
    (hx10 : s'.readReg64 .x10 =
      (byte (inputOf c.input) c.indices[σ.k + 1]).toBitVec.zeroExtend 64) :
    Inv base c entry (.objValue c.indices[σ.k + 1]) { σ with k := σ.k + 1 + 1 } d s' := by
  have hok := hinv.ok
  have hk1 := hok.k_pos
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) (by omega)
  have hm2 := idx_getD_lt c (a := σ.k) (b := σ.k + 1) (by omega) hlt2
  have hok' : StateOk c (inputOf c.input) (.objValue c.indices[σ.k + 1])
      { σ with k := σ.k + 1 + 1 } := by
    refine ⟨by simp, by show σ.k + 1 + 1 ≤ c.indices.size; omega,
      by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
      by simp; have := hok.count_le; omega, ?_, hok.bs_le,
      bs_first_of hok _ (by simp; omega) (by simp; omega),
      fun p hp => by
        simp only [Ctl.objValue.injEq, reduceCtorEq, false_or] at hp
        subst hp; show (inputOf c.input).idx.getD (σ.k + 1 + 1 - 1) 0 = _
        rw [show σ.k + 1 + 1 - 1 = σ.k + 1 by omega, idx_getD_eq c hlt2],
      fun _ => (hok.chain (by simp)).mono_k (by simp; omega), fun _ => hok.root_open (by simp)⟩
    simp only [pendingStrBytes, show σ.k + 1 + 1 - 1 = σ.k + 1 by omega]
    rw [idx_getD_eq c hlt2] at hm2 ⊢
    omega
  refine inv_transfer hinv hok' hpc' hrun' (by simp [hsp']) ?_ (fun i => by simp [hv])
    hx2 (by rw [hregs .x29 (by simp)]; have := hinv.x29; simpa using this) ?_ rfl rfl rfl rfl rfl
  · intro r hr
    rw [Arm64.State.readReg64_setPC]
    exact hregs r (by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h])
  · intro p hp
    simp only [Ctl.objValue.injEq, reduceCtorEq, false_or] at hp
    subst hp
    exact ⟨hx9, hx10⟩

/-- **The member-key code after the key string** at `back = base + kb` (site-generic):
    `NEXT; cmp w10, #0x3a; b.ne .Lfail; NEXT; cmp w10, #0x22; b.eq .Lo_str; DISPATCH_OBJ`,
    entered with the frame of `Inv` for the state after the key string (`InvExceptPC … .objCont`). -/
theorem ok_key_tail_spec (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (kb o1 o2 : BitVec 64) (hwf : c.WellFormed)
    (hpc : s.pc = base + kb) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + kb) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (kb + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf2 : (machineCode base).fetch (base + (kb + 8#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 58#12 false))
    (hf3 : (machineCode base).fetch (base + (kb + 12#64)) = some (.bCond .NE o1))
    (hf4 : (machineCode base).fetch (base + (kb + 16#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf5 : (machineCode base).fetch (base + (kb + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf6 : (machineCode base).fetch (base + (kb + 24#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (hf7 : (machineCode base).fetch (base + (kb + 28#64)) = some (.bCond .EQ o2))
    (hf8 : (machineCode base).fetch (base + (kb + 32#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf9 : (machineCode base).fetch (base + (kb + 36#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 3)))
    (hf10 : (machineCode base).fetch (base + (kb + 40#64)) = some (.br (.gpr 12#5)))
    (ho1 : base + (kb + 12#64) + o1 = base + Stage2Labels.fail)
    (ho2 : base + (kb + 28#64) + o2 = base + Stage2Labels.o_str)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hres : Result (inputOf c.input) (ok_keyRest (inputOf c.input) σ) r)
    (hcont : Continues base c entry r (ok_keyRest (inputOf c.input) σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  have hok := hinv.ok
  have hs : ∀ r : Reg, s.readReg64 r =
      (s.setPC (ctlPC base (inputOf c.input) .objCont)).readReg64 r := by
    intro r; rw [Arm64.State.readReg64_setPC]
  have hx0 : s.readReg64 .x0 = c.buf := (hs .x0).trans hinv.x0
  have hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k) := (hs .x2).trans hinv.x2
  have hx3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) :=
    (hs .x3).trans hinv.x3
  have hx7 : s.readReg64 .x7 = c.tables := (hs .x7).trans hinv.x7
  have hx18 : s.readReg64 .x18 = entry.readReg64 .x18 := (hs .x18).trans hinv.x18
  have hx24 : s.readReg64 .x24 = entry.sp - 432#64 + 128#64 := (hs .x24).trans hinv.x24
  have hsp : s.sp = entry.sp - 432#64 := by have := hinv.sp; simpa using this
  have hvr : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i := by
    intro i h1 h2; have := hinv.vregs i h1 h2; simpa using this
  have halign := hinv.sp_aligned
  have hd := hinv.sized
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hpj : ∀ j, (idxFinal c j).toNat < c.input.size := by
    intro j
    rw [idxFinal_toNat c hwf j hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h; exact hlt _ h
    · exact hlt 0 hn0
  have hroot := hok.root_open (by simp)
  rw [idx_getD_eq c hn0] at hroot
  unfold Run
  refine next_spec base c entry d s kb σ.k hpc hrun hf0 hf1 hx2 (by omega) hx0 (hpj _) ?_
  intro s1 hpc1 hkeep1 h2 h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc1
  have hk1r : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10] → s1.readReg64 r = s.readReg64 r := hr1
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  generalize hB1 : byte (inputOf c.input) (idxFinal c σ.k).toNat = b1 at *
  by_cases hb1 : b1 = 0x3a
  · -- `:`: the value's first entry
    have hlt : σ.k < c.indices.size := by
      rcases Nat.lt_or_ge σ.k c.indices.size with h | h
      · exact h
      · exfalso
        have hq : (idxFinal c σ.k).toNat = c.indices[0] := by
          rw [idxFinal_toNat c hwf σ.k hn0]
          simp only [show ¬ σ.k < c.indices.size by omega, ite_false, Array.getD, dif_pos hn0]
          rfl
        rw [hq] at hB1
        rw [← hB1] at hb1
        rcases hroot with h | h <;> rw [h] at hb1 <;> exact absurd hb1 (by decide)
    have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_true, Array.getD, dif_pos hlt]
      rfl
    rw [hpk] at hB1
    have hc : ¬ ((BitVec.zeroExtend 32 b1.toBitVec != 58#32) = true) := by
      subst hb1; decide
    rw [if_neg hc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ok_keyRest, next_some hlt] at hres hcont
    simp only [hB1, hb1, bne_self_eq_false, Bool.false_eq_true, ite_false] at hres hcont
    refine next_spec base c entry d _ (kb + 16#64) (σ.k + 1) (by simp) (by simp [hrun1]) hf4
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hf5)
      (by regs_simp [h2]) (by omega) (by regs_simp [hk1r .x0 (by simp), hx0]) (hpj _) ?_
    intro s2 hpc2 hkeep2 h2' h9' h10'
    obtain ⟨hrun2, hsp2, hr2, hv2⟩ := hkeep2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpc2
    have hk2r : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10] → s2.readReg64 r = s.readReg64 r := by
      intro r hr
      rw [hr2 r hr]; regs_simp []; exact hk1r r hr
    have hsp2' : s2.sp = s.sp := by rw [hsp2]; simp [hsp1]
    have hv2' : ∀ i, s2.readVReg128 i = s.readVReg128 i := by intro i; rw [hv2]; simp [hv1]
    clear hr2 hv2 hsp2 hr1 hv1 hsp1 h9 h10 h2
    wp_step
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    by_cases hlt2 : σ.k + 1 < c.indices.size
    · have hpk2 : (idxFinal c (σ.k + 1)).toNat = c.indices[σ.k + 1] := by
        rw [idxFinal_toNat c hwf _ hn0]
        simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
        rfl
      rw [hpk2] at h9' h10' ⊢
      have hnx := next_some (c := c) (σ := { σ with k := σ.k + 1 }) hlt2
      rw [hnx] at hres hcont
      refine
        (if hq : byte (inputOf c.input) c.indices[σ.k + 1] = 0x22 then ?_ else ?_)
      · -- a string value: `b.eq .Lo_str`
        have hc2 : (BitVec.zeroExtend 32 (byte (inputOf c.input) c.indices[σ.k + 1]).toBitVec ==
            34#32) = true := by rw [hq]; decide
        rw [if_pos hc2]
        refine hcont _ _ d _ (Reach.here _ _) ?_
        refine ok_value_inv hinv hlt2 ?_ (by simp [hrun2]) (by simp [hsp2']) ?_
          (fun i => by simp [hv2']) (by regs_simp [h2']) (by regs_simp [h9']) (by regs_simp [h10'])
        · simp [ctlPC, objHandler, classAt, hq, Stage2Tables.valueClass]
        · intro r hr
          regs_simp []
          exact hk2r r (by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h | h <;> simp [h])
      · have hc2 : ¬ (BitVec.zeroExtend 32 (byte (inputOf c.input) c.indices[σ.k + 1]).toBitVec ==
            34#32) = true := by
          intro h; apply hq
          apply UInt8.toBitVec_inj.mp
          simp at h; bv_decide
        rw [if_neg hc2]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine dispatch_obj_spec base c entry d _ (kb + 32#64)
          (byte (inputOf c.input) c.indices[σ.k + 1]).toBitVec (by simp) (by simp [hrun2]) hf8
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hf9)
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hf10)
          (by regs_simp [hk2r .x7 (by simp), hx7]) (by regs_simp [h10'])
          (by regs_simp [hk2r .x24 (by simp), hx24]) ?_
        intro s3 hpc3 hkeep3
        obtain ⟨hrun3, hsp3, hr3, hv3⟩ := hkeep3
        refine hcont _ _ d _ (Reach.here _ _) ?_
        refine ok_value_inv hinv hlt2 ?_ hrun3 (by rw [hsp3]; simp [hsp2']) ?_
          (fun i => by rw [hv3]; simp [hv2']) (by rw [hr3 .x2 (by simp)]; regs_simp [h2'])
          (by rw [hr3 .x9 (by simp)]; regs_simp [h9']) (by rw [hr3 .x10 (by simp)]; regs_simp [h10'])
        · rw [hpc3]; simp [ctlPC, classAt]
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          obtain ⟨a2, a9, a10, a11, a12⟩ := hr
          rw [hr3 r (by simp [a11, a12])]
          regs_simp []
          exact hk2r r (by simp [a2, a9, a10])
    · -- the indices are exhausted: the sentinel `[` / `{` is dispatched and rejected
      have hkn1 : σ.k + 1 = c.indices.size := by omega
      have hnx := next_none (c := c) (σ := { σ with k := σ.k + 1 }) hlt2
      rw [hnx] at hres
      rw [result_fail hres]
      have hpk2 : (idxFinal c (σ.k + 1)).toNat = c.indices[0] := by
        rw [idxFinal_toNat c hwf _ hn0]
        simp only [hlt2, ite_false, Array.getD, dif_pos hn0]
        rfl
      rw [hpk2] at h10' ⊢
      have hc2 : ¬ (BitVec.zeroExtend 32 (byte (inputOf c.input) c.indices[0]).toBitVec ==
          34#32) = true := by
        rcases hroot with h | h <;> rw [h] <;> decide
      rw [if_neg hc2]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine dispatch_obj_spec base c entry d _ (kb + 32#64)
        (byte (inputOf c.input) c.indices[0]).toBitVec (by simp) (by simp [hrun2]) hf8
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hf9)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hf10)
        (by regs_simp [hk2r .x7 (by simp), hx7]) (by regs_simp [h10'])
        (by regs_simp [hk2r .x24 (by simp), hx24]) ?_
      intro s3 hpc3 hkeep3
      obtain ⟨hrun3, hsp3, hr3, hv3⟩ := hkeep3
      exact ok_sentinel_open_fail base c entry d s3 _ (c.indices.size + 1) hwf hroot hpc3 hrun3
        (by rw [hsp3]; simp [hsp2', hsp]) halign
        (by rw [hr3 .x18 (by simp)]; regs_simp [hk2r .x18 (by simp), hx18])
        (fun i h1 h2 => by rw [hv3]; simp [hv2', hvr i h1 h2]) hd
        (by rw [hr3 .x2 (by simp)]; regs_simp [h2', hkn1])
        (by rw [hr3 .x3 (by simp)]; regs_simp [hk2r .x3 (by simp), hx3]) (by omega) (by omega)
  · -- not `:` (a sentinel's byte is `[` or `{`): `.Lfail`
    have hfail : ok_keyRest (inputOf c.input) σ = .fail := by
      by_cases hlt : σ.k < c.indices.size
      · have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
          rw [idxFinal_toNat c hwf σ.k hn0]
          simp only [hlt, ite_true, Array.getD, dif_pos hlt]
          rfl
        rw [hpk] at hB1
        rw [ok_keyRest, next_some hlt]
        simp only [hB1]
        rw [if_pos (by simpa using hb1)]
      · rw [ok_keyRest, next_none hlt]
    rw [hfail] at hres
    rw [result_fail hres]
    have hc : (BitVec.zeroExtend 32 b1.toBitVec != 58#32) = true := by
      have : b1.toBitVec ≠ 58#8 := by
        intro h; apply hb1; exact UInt8.toBitVec_inj.mp h
      simp; bv_decide
    rw [if_pos hc]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun1]) (by simp [hsp1, hsp]) halign
      (by regs_simp [hk1r .x18 (by simp), hx18]) (fun i h1 h2 => by simp [hv1, hvr i h1 h2]) hd

end SimdJson.Stage2
