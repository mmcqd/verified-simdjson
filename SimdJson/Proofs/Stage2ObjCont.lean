import SimdJson.Proofs.ObjCont.Keys

/-!
# Stage 2: after a member value, and strings as member values

* `obj_cont_spec_cont`, `obj_cont_spec_str`: `OBJ_CONT` (`NEXT; cmp w10, #','; b.ne
  .Lobj_not_comma; add x29, x29, #1; NEXT; cmp w10, #'"'; b.ne .Lfail; OBJ_KEY …`) at its two
  expansions, `.Lobject_continue` (`0x17b0`) and inline after `.Lo_str`'s `STRING` (`0xc90`),
  from the frame of `Inv` at `.objCont` (the site-generic `oc_cont_gen` with `oc_KeyAt` from
  `obj_key_spec`);
* `obj_cont : StringSlowStatement → ObjContStatement`;
* `obj_string : StringSlowStatement → ObjStringStatement`: `.Lo_str` (`STRING .Lo_str_slow`, then
  the inline `OBJ_CONT`), and its slow label (`bl .Lstring_slow; b .Lobject_continue`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`OBJ_CONT .Lks11, .Lkb11` at `.Lobject_continue`** (`0x17b0`), from the frame of `Inv` at
    `.objCont` for `σ`. -/
theorem obj_cont_spec_cont (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ : S) (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (hpc : s.pc = base + 0x17b0#64)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .objCont σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .objCont σ)) :
    Run base c entry r s (LiveMemory base c entry d) :=
  oc_cont_gen base c entry σ d s r 0x17b0#64 168#64 516#64 hwf hpc
    (stage2_fetch base oc_decode_0x17b0) (stage2_fetch base oc_decode_0x17b4)
    (stage2_fetch base oc_decode_0x17b8) (stage2_fetch base oc_decode_0x17bc)
    (stage2_fetch base oc_decode_0x17c0) (stage2_fetch base oc_decode_0x17c4)
    (stage2_fetch base oc_decode_0x17c8) (stage2_fetch base oc_decode_0x17cc)
    (stage2_fetch base oc_decode_0x17d0) (by bv_omega) (by bv_omega)
    (oc_key_at_cont hSlow base c entry hwf) hinv hres hcont

set_option maxHeartbeats 1000000 in
/-- **`OBJ_CONT .Lks1, .Lkb1` inline after `.Lo_str`'s `STRING`** (`0xc90`), from the frame of
    `Inv` at `.objCont` for `σ`. -/
theorem obj_cont_spec_str (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ : S) (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (hpc : s.pc = base + 0xc90#64)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .objCont σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .objCont σ)) :
    Run base c entry r s (LiveMemory base c entry d) :=
  oc_cont_gen base c entry σ d s r 0xc90#64 3016#64 3364#64 hwf hpc
    (stage2_fetch base oc_decode_0xc90) (stage2_fetch base oc_decode_0xc94)
    (stage2_fetch base oc_decode_0xc98) (stage2_fetch base oc_decode_0xc9c)
    (stage2_fetch base oc_decode_0xca0) (stage2_fetch base oc_decode_0xca4)
    (stage2_fetch base oc_decode_0xca8) (stage2_fetch base oc_decode_0xcac)
    (stage2_fetch base oc_decode_0xcb0) (by bv_omega) (by bv_omega)
    (oc_key_at_str hSlow base c entry hwf) hinv hres hcont

/-- **`.Lobject_continue`**, given the contract of `.Lstring_slow`. -/
theorem obj_cont (hSlow : StringSlowStatement) : ObjContStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  subst happ
  refine obj_cont_spec_cont hSlow base c entry σ d s r hwf (by rw [hinv.pc]; rfl) ?_ hres hcont
  unfold InvExceptPC
  rw [oc_setPC_self hinv.pc]
  exact hinv


/-! ## `.Lo_str` -/

/-- Value class `2` is exactly the byte `"` (= `valueClass_two` of `Stage2ArrString`). -/
theorem oc_valueClass_two (b : UInt8) (h : Stage2Tables.valueClass b.toNat = 2) : b = 0x22 := by
  unfold Stage2Tables.valueClass at h
  by_cases h1 : 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39
  · rw [if_pos h1] at h; exact absurd h (by decide)
  rw [if_neg h1] at h
  by_cases h2 : b.toNat = 0x22
  · apply UInt8.toNat_inj.mp; rw [h2]; rfl
  rw [if_neg h2] at h
  repeat' (split at h)
  all_goals exact absurd h (by decide)

/-- **From a string member value to the string's continuation** (the object analogue of
    `inv_arr_start`): once the routing prefix of `STRING` has run (writing only
    `x2, x11, x12, x15`), the state with `x2` put back is at `.objCont` for the same model state,
    except for the program counter. -/
theorem oc_inv_obj_start {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} {p : Nat} (hinv : Inv base c entry (.objValue p) σ d s)
    (hk : Keeps [.x2, .x11, .x12, .x15] s s') :
    InvExceptPC base c entry .objCont σ d
      (s'.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))) := by
  obtain ⟨hrun, hsp, hr, hv⟩ := hk
  have hok := hinv.ok
  have hok' : StateOk c (inputOf c.input) .objCont σ := by
    have hroom := hok.tape_room
    have hstr := hok.str_room
    simp only [pendingWords, pendingStrBytes] at hroom hstr
    exact ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
      hok.count_le,
      by show σ.str.size + pendingStrBytes .objCont ≤ _; simp only [pendingStrBytes]; omega,
      hok.bs_le, hok.bs_first,
      fun p hp => by simp at hp, fun _ => hok.chain (by simp), fun _ => hok.root_open (by simp)⟩
  unfold InvExceptPC
  refine inv_transfer hinv hok' (by simp) (by simp [hrun]) (by simp [hsp]) ?_
    (fun i => by simp [hv]) (by regs_simp []) ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
  · intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨a2, a9, a10, a11, a12, a13, a14, a15, a29⟩ := hr'
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2]
    exact hr r (by simp [a2, a11, a12, a15])
  · simp only [Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ (by decide : Reg.x29 ≠ Reg.x2)]
    rw [hr .x29 (by simp)]
    exact hinv.x29

set_option maxHeartbeats 1000000 in
/-- **A string as a member value** (`.Lo_str`: `STRING .Lo_str_slow`, then the inline
    `OBJ_CONT .Lks1, .Lkb1`; the slow label `bl .Lstring_slow; b .Lobject_continue`), given the
    contract of `.Lstring_slow`. -/
theorem obj_string (hSlow : StringSlowStatement) : ObjStringStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | objValue p =>
    simp only [objValueOf, List.mem_singleton] at happ
    have hcls : Stage2Tables.valueClass (byte (inputOf c.input) p).toNat = 2 := happ
    have hq : byte (inputOf c.input) p = 0x22 := oc_valueClass_two _ hcls
    have hok := hinv.ok
    have hn := indices_size_le c
    have hsz := hwf.size_lt_2GiB
    have hk1 : 1 ≤ σ.k := hok.k_pos
    have hkn : σ.k ≤ c.indices.size := hok.k_le
    have hn0 : 0 < c.indices.size := by omega
    have hvp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p := hok.value_at p (Or.inr rfl)
    have hroom : σ.str.size + 3 ≤ 3 * (p + 1) := by
      have := hok.str_room
      simp only [pendingStrBytes] at this
      rw [hvp] at this
      exact this
    have hp32 : p < 2 ^ 32 := by
      have e : (inputOf c.input).idx.getD (σ.k - 1) 0 = c.indices[σ.k - 1] :=
        idx_getD_eq c (by omega)
      have h2 : c.indices[σ.k - 1] < c.input.size :=
        (index_facts c.input).2 (σ.k - 1) (show σ.k - 1 < c.indices.size by omega)
      omega
    have hsome : ∀ σ', stringAt (inputOf c.input) σ p = some σ' →
        step (inputOf c.input) (.objValue p) σ = .next .objCont σ' := by
      intro σ' h; simp [step, SimdJson.Model.Stage2.value, hcls, h]
    have hnone : stringAt (inputOf c.input) σ p = none →
        step (inputOf c.input) (.objValue p) σ = .fail := by
      intro h; simp [step, SimdJson.Model.Stage2.value, hcls, h]
    have hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p := (hinv.x9 p (Or.inr rfl)).1
    have hpc : s.pc = base + 0xc34#64 := by
      rw [hinv.pc]; simp [ctlPC, classAt, hcls, objHandler]
    unfold Run
    refine string_prefix_spec base c entry d s 0xc34#64 264#64 248#64 (base + 0xd44#64) σ.k p hpc
      hinv.running (stage2_fetch base oc_decode_0xc34) (stage2_fetch base oc_decode_0xc38)
      (stage2_fetch base oc_decode_0xc3c) (stage2_fetch base oc_decode_0xc40)
      (stage2_fetch base oc_decode_0xc44) (stage2_fetch base oc_decode_0xc48)
      (stage2_fetch base oc_decode_0xc4c) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
      hinv.x2 (by omega) hx9 hp32 ?_ ?_
    · -- the slow label
      intro s' hpc' hk' hx2' hx11' hx12'
      have hx8 : s'.readReg64 .x8 = s.readReg64 .x8 := hk'.2.2.1 .x8 (by simp)
      refine string_slow_site hSlow base c entry .objCont σ d s' r p (base + 0xd44#64) 3224#64
        2664#64 hwf (Or.inr (Or.inl rfl)) hpc' hk'.1 (stage2_fetch base oc_decode_0xd44) ?_ ?_ ?_
        (oc_inv_obj_start hinv hk') hx2' hvp hq (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9) hx11'
        ?_ hroom ?_
      · rw [BitVec.add_assoc]; exact stage2_fetch base oc_decode_0xd48
      · rw [BitVec.add_assoc]; rfl
      · simp only [ctlPC, BitVec.add_assoc]; rfl
      · intro hk hle
        have hm := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
        have hq32 := (idxFinal c σ.k).isLt
        have e1 : (idxFinal c σ.k).toNat = (inputOf c.input).idx.getD σ.k 0 := by
          rw [idxFinal_toNat c hwf σ.k hn0, if_pos hk]; rfl
        rw [hx8] at hle
        obtain ⟨a, b⟩ := hx12' hle
        have e : ((idxFinal c σ.k).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 =
            (idxFinal c σ.k).toNat - p - 1 := by omega
        rw [e] at a b
        exact ⟨a, b⟩
      · split
        · rename_i σ' hσ
          intro d' s'' hi
          exact hcont _ _ d' s'' (by rw [hsome σ' hσ]; exact Reach.here _ _) hi
        · rename_i hσ
          rw [hnone hσ] at hres
          exact result_fail hres
    · -- the inline copy, then the inline `OBJ_CONT`
      intro s' hpc' hk' hx2' hx11' hle hlen hx12 hx15
      refine string_inline_spec base c entry .objCont σ d s' 0xc34#64 p hwf (Or.inr (Or.inl rfl))
        hpc' hk'.1 (stage2_fetch base oc_decode_0xc50) (stage2_fetch base oc_decode_0xc54)
        (stage2_fetch base oc_decode_0xc58) (stage2_fetch base oc_decode_0xc5c)
        (stage2_fetch base oc_decode_0xc60) (stage2_fetch base oc_decode_0xc64)
        (stage2_fetch base oc_decode_0xc68) (stage2_fetch base oc_decode_0xc6c)
        (stage2_fetch base oc_decode_0xc70) (stage2_fetch base oc_decode_0xc74)
        (stage2_fetch base oc_decode_0xc78) (stage2_fetch base oc_decode_0xc7c)
        (stage2_fetch base oc_decode_0xc80) (stage2_fetch base oc_decode_0xc84)
        (stage2_fetch base oc_decode_0xc88) (stage2_fetch base oc_decode_0xc8c)
        (oc_inv_obj_start hinv hk') hx2' hvp (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9)
        (by rw [hk'.2.2.1 .x8 (by simp)]; exact hle) hlen hx12 hx15 hroom ?_
      intro σ' d' s'' hσ hinv' hpc''
      have hst := hsome σ' hσ
      rw [hst] at hres hcont
      refine obj_cont_spec_str hSlow base c entry σ' d' s'' r hwf (by rw [hpc'']; rfl) hinv'
        (by cases hres; assumption) ?_
      intro ctl' σ'' d'' s''' hreach hi
      exact hcont ctl' σ'' d'' s''' (Reach.later hreach) hi
  | _ => simp [objValueOf] at happ

end SimdJson.Stage2
