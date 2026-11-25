import SimdJson.Proofs.StringSlow.CopyRest

/-!
# `.Lstring_copy_long`: the whole stretch

From the label to `ret`, for a string without escape longer than 32 bytes: the machine appends
what `stringAt` says and returns with `Inv` at the caller's control point.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt pushString le32)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.NeonSteps (lane8)

set_option linter.literalFetch false

theorem ofs (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ctrlIn_any (c : Call) (a len : Nat) (P : Nat → Prop) (hP : ∀ t, t < len → P t)
    (ha : a + len ≤ c.input.size) :
    CtrlIn (inBuf c) a len P ↔ ((c.input.data.extract a (a + len)).toList.any (· < 0x20)) = true := by
  rw [List.any_eq_true]
  unfold CtrlIn
  constructor
  · rintro ⟨t, ht, _, hlt⟩
    refine ⟨_, List.getElem_mem (by rw [content_length c a len ha]; exact ht), ?_⟩
    rw [content_getElem c a len t ha ht] at hlt
    simpa [UInt8.lt_iff_toNat_lt] using hlt
  · rintro ⟨x, hx, hlt⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [content_length c a len ha] at ht
    refine ⟨t, ht, hP t ht, ?_⟩
    rw [content_getElem c a len t ha ht]
    simpa [UInt8.lt_iff_toNat_lt] using hlt

set_option maxHeartbeats 1000000 in
/-- **`.Lstring_copy_long`**: from the routine's entry state `s` (moved to the label), a string
    without escape of length `len = q - p - 1 > 32` is appended as `stringAt` says. -/
theorem copy_long (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hwf : c.WellFormed) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hpc : s.pc = base + Stage2Labels.string_copy_long)
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hk : σ.k < c.indices.size) (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hlen : 32 < c.indices[σ.k] - p - 1)
    (hx12 : s.readReg64 .x12 = BitVec.ofNat 64 (c.indices[σ.k] - p - 1))
    (hbs : c.indices[σ.k] ≤ σ.bs)
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hret : RoutineReturns base c entry cont r (s.readReg64 .x30)
      (stringAt (inputOf c.input) σ p)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hrun : s.status = .Running := by have := hinv.running; simpa [InvExceptPC] using this
  have hsz := hwf.size_lt_2GiB
  have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 σ.k hk
  have hpq : p < c.indices[σ.k] := by
    have h1 := hok.k_pos
    rw [← hp]
    have := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
    rw [idx_getD_eq c hk] at this
    exact this
  have hσ := stringAt_long (inputOf c.input) σ p hk hbs
  rw [hσ] at hret
  unfold RoutineReturns at hret
  have hR : ∀ r : Reg, r ≠ .x2 → ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
      (ctlPC base (inputOf c.input) cont)).readReg64 r = s.readReg64 r := by
    intro r h; rw [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h]
  have hx0 := (hR .x0 (by decide)).symm.trans hinv.x0
  have hx4 := (hR .x4 (by decide)).symm.trans hinv.x4
  have hx5 := (hR .x5 (by decide)).symm.trans hinv.x5
  have hx28 := (hR .x28 (by decide)).symm.trans hinv.x28
  have hx19 := (hR .x19 (by decide)).symm.trans hinv.x19
  have h8 := hinv.x8
  rw [hR .x8 (by decide)] at h8
  have h25 := hinv.v25
  simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64] at h25
  have hT : σ.tape.size + 1 ≤ 2 * σ.k + 1 + 1 := by
    have := hok.tape_room
    rcases hcont with h | h | h <;> subst h <;> simp [pendingWords] at this <;> omega
  have hcap := hwf.tape_has_room
  have hdl : d.str.length = 3 * c.input.size + 64 := hinv.sized.str
  have hib := inBuf_length c hwf
  have hq2 : (inputOf c.input).idx[σ.k]'hk = c.indices[σ.k] := rfl
  have hf := bs_first_of hok (σ.k + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel, idx_getD_eq c hk] at hf
  generalize hQ : c.indices[σ.k] = q at *
  have hqv : q = p + 1 + (q - p - 1) := by omega
  generalize hLv : q - p - 1 = len at *
  subst hqv
  have hcl : ((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList.length =
      len := by
    rw [hq2]; exact content_length c (p + 1) len (by omega)
  have hstok := stateOk_string hcont hok hk
      ((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList
      ((((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList.any (· < 0x20)))
      σ.bs p hp (by rw [hQ]; omega) hroom (by rw [hQ, hcl]; omega) hok.bs_le (by rw [hQ]; exact hf)
  have hct : ∀ t (ht : t < len), (inBuf c).getD (p + 1 + t) 0#8 =
      ((((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList[t]'(by
        rw [hcl]; exact ht))).toBitVec := fun t ht => by
    rw [inBuf_getD c _ (by omega)]; simp [hq2]; rfl
  have hci : ∀ j' : Nat, len ≤ 32 * j' + 32 →
      (CtrlIn (inBuf c) (p + 1) len (fun t => t < 32 * j' ∨ len - 32 ≤ t) ↔
      (((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList.any
        (· < 0x20)) = true) := by
    intro j' hj
    rw [hq2]
    exact ctrlIn_any c (p + 1) len (fun t => t < 32 * j' ∨ len - 32 ≤ t)
      (fun t ht => by by_cases h : t < 32 * j'; exact Or.inl h; exact Or.inr (by omega)) (by omega)
  generalize ((inputOf c.input).bytes.extract (p + 1) ((inputOf c.input).idx[σ.k]'hk)).toList = C
    at hcl hct hci hstok hret
  subst hcl
  refine copy_long_prefix base c entry d s r σ.tape.size σ.str.size p C.length
    hpc hrun hx0 hx4 hx5 hx28 hx19 hx9 hx12 (by omega) (by omega) (by omega) ?_
  intro S1 hpc1 hrun1 hsp1 hregs1 hv1 h4 h13 h14 h5 h10
  refine copy_long_rest base c entry r hwf _ S1 (p + 1) C.length (σ.str.size + 4)
    hpc1 hrun1 (by rw [h13]; exact ofs _ _ 1) (by rw [h14]; exact ofs _ _ 4)
    (by rw [h5, ofs _ _ 4, ofs]) (by rw [h10, ofs _ _ 1, ofs]) ?_ hlen (by omega)
    (by simp [ByteSlice.write32_length _ _ _ (show σ.str.size + 4 ≤ d.str.length by omega)]; omega) ?_
  · rw [hregs1 _ (by simp)]; exact hx12
  intro S' j' hpc' hk' hj1 hj2 h5' hlow
  have hreg : ∀ r : Reg, r ∉ [Reg.x4, .x5, .x10, .x13, .x14, .x15] → S'.readReg64 r = s.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hk'.2.2.1 r (by simp [hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]),
      hregs1 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1])]
  refine hret _ S' ?_ (by rw [hpc', hregs1 _ (by simp)])
  refine inv_after_string hcont hinv hstok ?sized hk'.1 (by rw [hk'.2.1, hsp1]) ?regs ?vr ?x2 ?x4 ?x5
    ?x8 ?v25 rfl rfl ?tape ?str
  case sized =>
    refine ⟨?_, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩
    have hw32 := ByteSlice.write32_length d.str σ.str.size
      ((BitVec.ofNat 64 C.length).truncate 32) (by omega)
    have hbl := blit_length (ByteSlice.write32 d.str σ.str.size
      ((BitVec.ofNat 64 C.length).truncate 32)) (inBuf c) (σ.str.size + 4) (p + 1) (32 * j' + 32)
    have hw8 := ByteSlice.write8_length (blit (ByteSlice.write32 d.str σ.str.size
      ((BitVec.ofNat 64 C.length).truncate 32)) (inBuf c) (σ.str.size + 4) (p + 1)
      (32 * j' + 32)) (σ.str.size + 4 + C.length) 0#8 (by rw [hbl, hw32]; omega)
    exact hw8.trans (hbl.trans (hw32.trans hinv.sized.str))
  case regs =>
    intro r hr
    apply hreg r
    intro hm
    apply hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> simp [h]
  case vr =>
    intro i hi
    rw [hk'.2.2.2 i hi, hv1]
  case x2 =>
    rw [hreg _ (by simp)]; simpa [pushString] using hx2
  case x4 =>
    rw [hk'.2.2.1 _ (by simp), h4]; simp only [pushString, Array.size_push]
    rw [show 8 * (σ.tape.size + 1) = 8 * σ.tape.size + 8 by omega, ← ofs]
  case x5 =>
    rw [h5']; simp only [pushString, Array.size_append, List.size_toArray, List.length_append,
      le32, List.length_cons, List.length_nil]
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ofs]
    congr 2; omega
  case x8 =>
    rw [hreg _ (by simp)]; simpa [pushString] using h8
  case v25 =>
    show _ ↔ Low _
    rw [hlow, hv1, hci j' (by omega)]
    unfold Low
    rw [← h25]
    simp only [pushString, Bool.or_eq_true]
  case tape =>
    intro i hi h1
    simp only [pushString, Array.size_push] at hi ⊢
    by_cases he : i = σ.tape.size
    · subst he; simp [u64Set]
    · have hl : i < σ.tape.size := by omega
      simp only [u64Set, if_neg he, Array.getElem_push_lt hl]
      exact hinv.tape i hl h1
  case str =>
    intro i hi
    simp only [pushString] at hi ⊢
    exact long_str c d.str σ.str (p + 1) C.length (32 * j' + 32) C hinv.str
      (by omega) (by omega) (by omega) (by omega) rfl hct i hi

end SimdJson.Stage2
