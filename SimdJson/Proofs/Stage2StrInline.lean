import SimdJson.Proofs.StrInline.RunVec
import SimdJson.Proofs.StrInline.RunStore

/-!
# Stage 2 strings: the inline copy of the `STRING` macro

`string_inline_spec`: the second half of the `STRING` macro at any site (the 16 instructions
after the routing prefix of `string_prefix_spec`), which copies an escape-free string of at
most 32 bytes: it ends with `Inv` at the site's continuation for the model state `stringAt`
returns.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt pushString)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)
open SimdJson.Proofs.NeonSteps (lane8)

set_option linter.literalFetch false

set_option maxHeartbeats 400000 in
/-- **The inline copy of `STRING`** at the site `base + k` (the instructions at `k + 28 …
    k + 88`), entered from the fast exit of `string_prefix_spec` reading index entry `σ.k` with
    `w9 = p` the opening quote: it appends the string as `stringAt` says and reaches
    `base + (k + 92)` with `Inv` at `cont` for the new model state. -/
theorem string_inline_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (k : BitVec 64) (p : Nat)
    (hwf : c.WellFormed) (hcont : AfterScalar cont)
    (hpc : s.pc = base + (k + 28#64)) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 0#5) (.gpr 9#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 13#5) 0#64)))
    (hf3 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubExt .W64 .SUB (.gpr 10#5) .sp (.gpr 12#5) .UXTX 0))
    (hf4 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.ldpSimd .Q128 2#5 3#5 (.Offset (.gpr 10#5) 400#64)))
    (hf5 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.simdThreeSame true false 2#2 2#5 3#5 0#5 2#5))
    (hf6 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.simdThreeSame true false 2#2 3#5 3#5 1#5 3#5))
    (hf7 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.simdThreeSame true true 0#2 3#5 13#5 2#5 2#5))
    (hf8 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.simdThreeSame true true 0#2 2#5 13#5 25#5 25#5))
    (hf9 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.addSubShift .W64 .SUB (.gpr 14#5) (.gpr 5#5) (.gpr 28#5) .LSL 0))
    (hf10 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 19#5) .LSL 0))
    (hf11 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.str .X64 (.gpr 14#5) (.PostIndex (.gpr 4#5) 8#64)))
    (hf12 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.str .W32 (.gpr 12#5) (.PostIndex (.gpr 5#5) 4#64)))
    (hf13 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.stpSimd .Q128 0#5 1#5 (.Offset (.gpr 5#5) 0#64)))
    (hf14 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.str .B8 .xzr (.RegOffset (.gpr 5#5) (.gpr 12#5) .UXTX 0)))
    (hf15 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 15#5) .LSL 0))
    (hinv : InvExceptPC base c entry cont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hle : (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat)
    (hlen : ((idxFinal c σ.k).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 ≤ 32)
    (hx12 : s.readReg64 .x12 = BitVec.ofNat 64 (((idxFinal c σ.k).toNat + 2 ^ 32 - p - 1) % 2 ^ 32))
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 (((idxFinal c σ.k).toNat + 2 ^ 32 - p) % 2 ^ 32))
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hnext : ∀ (σ' : S) (d' : Data) (s' : State), stringAt (inputOf c.input) σ p = some σ' →
      InvExceptPC base c entry cont σ' d' s' → s'.pc = base + (k + 92#64) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d') post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  unfold InvExceptPC at hinv
  have hok := hinv.ok
  have hs : ∀ r : Reg, r ≠ .x2 → s.readReg64 r =
      ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
        (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr]
  have hx0 : s.readReg64 .x0 = c.buf := (hs .x0 (by simp)).trans hinv.x0
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) :=
    (hs .x4 (by simp)).trans hinv.x4
  have hx5 : s.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 σ.str.size :=
    (hs .x5 (by simp)).trans hinv.x5
  have hx19 : s.readReg64 .x19 = 0x2200000000000000#64 := (hs .x19 (by simp)).trans hinv.x19
  have hx28 : s.readReg64 .x28 = c.strbuf := (hs .x28 (by simp)).trans hinv.x28
  have hsp : s.sp = entry.sp - 432#64 := by have := hinv.sp; simpa using this
  have hv : ∀ i, s.readVReg128 i = ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
        (ctlPC base (inputOf c.input) cont)).readVReg128 i := by intro i; simp
  -- arithmetic facts
  have hsz := hwf.size_lt_2GiB
  have hn := indices_size_le c
  have hk1 := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hp' : c.indices[σ.k - 1] = p := by rw [← hp, idx_getD_eq c (by omega)]
  have hpl : p < c.input.size := by rw [← hp']; exact (index_facts c.input).2 _ _
  have hk : σ.k < c.indices.size := by
    rcases Nat.lt_or_ge σ.k c.indices.size with h | h
    · exact h
    · exfalso
      have hq0 : (idxFinal c σ.k).toNat = c.indices[0] := by
        rw [idxFinal_toNat c hwf σ.k hn0]
        simp only [show ¬ σ.k < c.indices.size by omega, ite_false, Array.getD, dif_pos hn0]
        rfl
      have h0p : c.indices[0] ≤ p := by
        rw [← hp']
        rcases Nat.eq_zero_or_pos (σ.k - 1) with h0 | h0
        · simp only [h0]; exact Nat.le_refl _
        · have := idx_getD_lt c (a := 0) (b := σ.k - 1) h0 (by omega)
          rw [idx_getD_eq c hn0, idx_getD_eq c (by omega)] at this
          omega
      rw [hq0] at hlen
      omega
  have hqk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    simp only [hk, ite_true, Array.getD, dif_pos hk]
    rfl
  have hpq : p < c.indices[σ.k] := by
    have := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
    rw [idx_getD_eq c (by omega), idx_getD_eq c hk, hp'] at this
    exact this
  have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 _ _
  rw [hqk] at hle hlen hx12 hx15
  generalize hQ : c.indices[σ.k] = q at hle hlen hx12 hx15 hpq hqs
  have hlen' : q - p - 1 ≤ 32 := by omega
  have e12 : (q + 2 ^ 32 - p - 1) % 2 ^ 32 = q - p - 1 := by omega
  have e15 : (q + 2 ^ 32 - p) % 2 ^ 32 = q - p - 1 + 1 := by omega
  rw [e12] at hx12
  rw [e15] at hx15
  have hqbs : c.indices[σ.k] ≤ σ.bs := by
    rw [hQ]
    have h8 : s.readReg64 .x8 = _ := hs .x8 (by simp)
    rcases hinv.x8 with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [h8] at hle; omega
    · omega
  have hst := stringAt_inline c σ p hk hqbs
  rw [hQ] at hst
  have hdl : d.str.length = c.strbufCap := hinv.sized.str
  have hcap : c.strbufCap = 3 * c.input.size + 64 := rfl
  have htr := hok.tape_room
  have hpw : pendingWords cont = 0 := by rcases hcont with h | h | h <;> subst h <;> rfl
  have htc := hwf.tape_has_room
  have htm : σ.tape.size < c.tapeCap := by omega
  have hcl : (contentOf c p q).length = q - p - 1 := by
    rw [contentOf_length c p q (by omega)]; omega
  have hsrc : ∀ j (h : j < (contentOf c p q).length),
      (inPad c).getD (p + 1 + j) 0#8 = ((contentOf c p q)[j]).toBitVec := by
    intro j hj
    rw [contentOf_getElem c p q j hj, inPad_getD c _ (by omega)]
  have hok' := stateOk_stringI hcont hok hk hQ hpq hroom hcl hpw
  have hl4 : (SimdJson.Model.Stage2.le32 (q - p - 1)).length = 4 := rfl
  refine inline_vec_spec base c entry d s k p (q - p - 1) hwf hpc hrun hf0 hf1 hf2 hf3 hf4 hf5 hf6
    hf7 hf8 hx0 hx9 hx12 hsp hpl hlen' ?_
  intro s1 hpc1 hrun1 hsp1 hr1 hv1 e0 e1 e2 e3 hv25
  refine inline_store_spec base c entry d s1 k σ.tape.size σ.str.size (q - p - 1) _ _ _ _ hpc1 hrun1
    hf9 hf10 hf11 hf12 hf13 hf14 hf15 (by rw [hr1 .x4 (by simp)]; exact hx4) htm
    (by rw [hr1 .x5 (by simp)]; exact hx5) (by rw [hr1 .x28 (by simp)]; exact hx28)
    (by rw [hr1 .x19 (by simp)]; exact hx19) (by rw [hr1 .x12 (by simp)]; exact hx12)
    (by rw [hr1 .x15 (by simp)]; exact hx15) e0 e1 e2 e3 hlen' (by omega) (by omega) ?_
  intro s2 hpc2 hrun2 hsp2 hr2 hv2 h4 h5
  rw [storeList_eq]
  refine hnext _ { d with
    tape := u64Set d.tape σ.tape.size (Tape.word Tape.tagString σ.str.size).toBitVec,
    str := copyList d.str (inPad c) σ.str.size (q - p - 1) (p + 1) (BitVec.ofNat 32 (q - p - 1)) }
    s2 hst ?_ hpc2
  unfold InvExceptPC
  have hhs : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x5, .x10, .x11, .x12, .x13, .x14, .x15] →
      (s2.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r =
      ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
        (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a4, a5, a10, a11, a12, a13, a14, a15⟩ := hr
    rw [Arm64.State.readReg64_setPC, hr2 r (by simp [a4, a5, a14]), hr1 r (by simp [a10, a13]),
      hs r a2]
  refine inv_string hcont hinv hok' (by simp) (by simp [hrun2]) (by simp [hsp2, hsp1, hsp]) hhs
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl
  · intro i h4 h25
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64]
    rw [hv2 i, hv1 i h4 h25]
  · rw [Arm64.State.readReg64_setPC, hr2 .x2 (by simp), hr1 .x2 (by simp), hx2]
    rfl
  · rw [Arm64.State.readReg64_setPC, h4]
    simp only [pushString, Array.size_push]
  · rw [Arm64.State.readReg64_setPC, h5]
    simp only [pushString, Array.size_append, List.size_toArray, List.length_append, hl4, hcl,
      List.length_singleton]
  · -- `v25`
    have hold : σ.ctrl = true ↔ ∃ i : Fin 16, (lane8 (s.readVReg128 25#5) i).toNat < 0x20 := by
      have h := hinv.v25
      rw [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64] at h
      exact h
    have hany : ((contentOf c p q).any (· < 0x20)) = true ↔
        ∃ j, j < q - p - 1 ∧ ((inPad c).getD (p + 1 + j) 0#8).toNat < 0x20 := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hlt⟩
        obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
        refine ⟨j, hcl ▸ hj, ?_⟩
        rw [hsrc j hj, hjx]
        have := of_decide_eq_true hlt
        exact this
      · rintro ⟨j, hj, hlt⟩
        have hj' : j < (contentOf c p q).length := by omega
        refine ⟨_, List.getElem_mem hj', ?_⟩
        rw [hsrc j hj'] at hlt
        exact decide_eq_true hlt
    simp only [pushString, ProofLib.State.readVReg128_setPC, hv2 25#5]
    rw [Bool.or_eq_true, hold, hany, hv25]
  · exact ⟨by
      show (copyList d.str (inPad c) σ.str.size (q - p - 1) (p + 1) _).length = _
      rw [copyList_length _ _ _ _ _ _ (by omega) hlen']; exact hdl,
      hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩
  · intro i hi h1
    simp only [pushString, Array.size_push] at hi ⊢
    simp only [u64Set]
    by_cases he : i = σ.tape.size
    · subst he; simp
    · rw [if_neg he, Array.getElem_push_lt (by omega)]
      exact hinv.tape i (by omega) h1
  · have h := copyList_str d.str (inPad c) σ.str (contentOf c p q) (p + 1) hinv.str (by omega)
      (by omega) hsrc
    rw [show q - p - 1 = (contentOf c p q).length from hcl.symm]
    exact h

end SimdJson.Stage2
