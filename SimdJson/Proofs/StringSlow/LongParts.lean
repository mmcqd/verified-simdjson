import SimdJson.Proofs.StringSlow.CopyLoop
import SimdJson.Proofs.StringSlow.Entry

/-!
# `.Lstring_copy_long`: parts

The model's result for a long string, `Inv` after the routine (shared with the escape path), and
small step lemmas over abstract states.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt pushString)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.NeonSteps (lane8)

set_option linter.literalFetch false

/-- `readReg64` through `writeReg64` / `writeVReg128` / `setMem` / `setPC` chains. -/
local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*] $(loc)?)

/-- The model's result for a string without escape. -/
theorem stringAt_long (inp : Input) (σ : S) (p : Nat) (hk : σ.k < inp.idx.size)
    (hbs : inp.idx[σ.k] ≤ σ.bs) :
    stringAt inp σ p = some (pushString { σ with k := σ.k + 1 }
      (inp.bytes.extract (p + 1) inp.idx[σ.k]).toList
      ((inp.bytes.extract (p + 1) inp.idx[σ.k]).toList.any (· < 0x20)) σ.bs) := by
  unfold stringAt
  rw [dif_pos hk]
  simp only
  rw [if_neg (by omega)]

/-- **`Inv` after the routine** (either path): the registers it does not write, the new pointer
    and state registers, the new memory contents. -/
theorem inv_after_string {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ σ' : S}
    {d d' : Data} {s s' : State} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hok' : StateOk c (inputOf c.input) cont σ') (hsized : d'.WellSized c)
    (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 25#5] → s'.readVReg128 i = s.readVReg128 i)
    (hx2 : s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ'.k))
    (hx4 : s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ'.tape.size))
    (hx5 : s'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 σ'.str.size)
    (hx8 : (σ'.bs < c.input.size ∧ (s'.readReg64 .x8).toNat = σ'.bs) ∨
       (σ'.bs = c.input.size ∧ c.input.size ≤ (s'.readReg64 .x8).toNat))
    (hv25 : σ'.ctrl = true ↔ ∃ i : Fin 16, (lane8 (s'.readVReg128 25#5) i).toNat < 0x20)
    (hscope : σ'.scope = σ.scope) (hcount : σ'.count = σ.count)
    (htape : ∀ i (h : i < σ'.tape.size), 1 ≤ i → d'.tape i = (σ'.tape[i]).toBitVec)
    (hstr : ∀ i (h : i < σ'.str.size), d'.str[i]? = some (σ'.str[i]).toBitVec) :
    InvExceptPC base c entry cont σ' d' s' := by
  unfold InvExceptPC at hinv ⊢
  have k : ∀ r : Reg, r ≠ .x2 → r ∉ [Reg.x2, .x4, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      ((s'.setPC (ctlPC base (inputOf c.input) cont))).readReg64 r =
      ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
        (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r h2 hr
    rw [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2, hregs r hr]
  have kv : ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 25#5] →
      (s'.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i =
      ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
        (ctlPC base (inputOf c.input) cont)).readVReg128 i := by
    intro i hi
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64]
    exact hv i hi
  refine
    { ok := hok', sized := hsized, pc := by simp, running := by simp [hrun'],
      sp := by have := hinv.sp; simp at this ⊢; rw [hsp']; exact this,
      sp_aligned := hinv.sp_aligned,
      x18 := (k .x18 (by decide) (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (kv i (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at h1 h2)).trans
          (hinv.vregs i h1 h2),
      x0 := (k .x0 (by decide) (by simp)).trans hinv.x0, x1 := (k .x1 (by decide) (by simp)).trans hinv.x1,
      x2 := by rw [Arm64.State.readReg64_setPC]; exact hx2,
      x3 := (k .x3 (by decide) (by simp)).trans hinv.x3,
      x4 := by rw [Arm64.State.readReg64_setPC]; exact hx4,
      x5 := by rw [Arm64.State.readReg64_setPC]; exact hx5,
      x6 := (k .x6 (by decide) (by simp)).trans hinv.x6, x7 := (k .x7 (by decide) (by simp)).trans hinv.x7,
      x16 := by rw [k .x16 (by decide) (by simp), hscope]; exact hinv.x16,
      x17 := (k .x17 (by decide) (by simp)).trans hinv.x17,
      x28 := (k .x28 (by decide) (by simp)).trans hinv.x28,
      x8 := by rw [Arm64.State.readReg64_setPC]; exact hx8,
      x29 := by rw [k .x29 (by decide) (by simp), hcount]; exact hinv.x29,
      v25 := by rw [ProofLib.State.readVReg128_setPC]; exact hv25,
      x9 := fun p hp => by rcases hcont with h | h | h <;> subst h <;> simp at hp,
      x19 := (k .x19 (by decide) (by simp)).trans hinv.x19, x20 := (k .x20 (by decide) (by simp)).trans hinv.x20,
      x21 := (k .x21 (by decide) (by simp)).trans hinv.x21, x22 := (k .x22 (by decide) (by simp)).trans hinv.x22,
      x23 := (k .x23 (by decide) (by simp)).trans hinv.x23, x24 := (k .x24 (by decide) (by simp)).trans hinv.x24,
      x25 := (k .x25 (by decide) (by simp)).trans hinv.x25, x26 := (k .x26 (by decide) (by simp)).trans hinv.x26,
      x27 := (k .x27 (by decide) (by simp)).trans hinv.x27,
      v16 := (kv _ (by decide)).trans hinv.v16, v17 := (kv _ (by decide)).trans hinv.v17,
      v18 := (kv _ (by decide)).trans hinv.v18, v19 := (kv _ (by decide)).trans hinv.v19,
      v20 := (kv _ (by decide)).trans hinv.v20, v21 := (kv _ (by decide)).trans hinv.v21,
      v22 := (kv _ (by decide)).trans hinv.v22, v23 := (kv _ (by decide)).trans hinv.v23,
      v24 := (kv _ (by decide)).trans hinv.v24,
      tape := htape, str := hstr }

theorem KeepsV.mono {ws ws' : List Reg} {vs vs' : List (BitVec 5)} {s s' : State}
    (h : KeepsV ws vs s s') (hw : ∀ r, r ∈ ws → r ∈ ws') (hv : ∀ i, i ∈ vs → i ∈ vs') :
    KeepsV ws' vs' s s' :=
  ⟨h.1, h.2.1, fun r hr => h.2.2.1 r (fun h' => hr (hw r h')),
    fun i hi => h.2.2.2 i (fun h' => hi (hv i h'))⟩

/-- `add x13, x0, x9; add x13, x13, #1; mov x14, x5; add x5, x5, x12; add x10, x13, x12`. -/
theorem long_setup {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (S : State) (A B L D : BitVec 64)
    (hpc : S.pc = base + 0x1d08#64) (hrun : S.status = .Running)
    (h0 : S.readReg64 .x0 = A) (h9 : S.readReg64 .x9 = B) (h12 : S.readReg64 .x12 = L)
    (h5 : S.readReg64 .x5 = D)
    (hnext : ∀ S' : State, S'.pc = base + 0x1d1c#64 → KeepsV [.x5, .x10, .x13, .x14] [] S S' →
      S'.readReg64 .x13 = A + B + 1#64 → S'.readReg64 .x14 = D → S'.readReg64 .x5 = D + L →
      S'.readReg64 .x10 = A + B + 1#64 + L → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf4 := stage2_fetch base stage2_decode_0x1d08
  have hf5 := stage2_fetch base stage2_decode_0x1d0c
  have hf6 := stage2_fetch base stage2_decode_0x1d10
  have hf7 := stage2_fetch base stage2_decode_0x1d14
  have hf8 := stage2_fetch base stage2_decode_0x1d18
  have h0' : S.readReg64 (Reg.gpr 0#5) = A := h0
  have h9' : S.readReg64 (Reg.gpr 9#5) = B := h9
  have h12' : S.readReg64 (Reg.gpr 12#5) = L := h12
  have h5' : S.readReg64 (Reg.gpr 5#5) = D := h5
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine hnext _ (by simp) ⟨by simp [hrun], by simp, ?_, fun i _ => by simp⟩ (by rregs [])
    (by rregs [h5']) (by rregs [h5', h12']) (by rregs [h12'])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a5, a10, a13, a14⟩ := hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a5,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14]

/-- `sub x15, x12, #32` at `0x1d24`. -/
theorem long_sub15 {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (S : State) (L : BitVec 64)
    (hpc : S.pc = base + 0x1d24#64) (hrun : S.status = .Running) (h12 : S.readReg64 .x12 = L)
    (hnext : SepWP (machineCode base) target_pc
      ((S.writeReg64 .x15 (L - 32#64)).setPC (base + 0x1d28#64)) P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf := stage2_fetch base stage2_decode_0x1d24
  have h12' : S.readReg64 (Reg.gpr 12#5) = L := h12
  wp_step
  exact hnext

theorem KeepsV.rfl' {ws : List Reg} {vs : List (BitVec 5)} {s : State} (h : s.status = .Running) :
    KeepsV ws vs s s := ⟨h, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end SimdJson.Stage2
