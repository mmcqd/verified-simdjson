import SimdJson.Proofs.StrInline.Model

/-!
# Stage 2 strings, inline copy: `Inv` after the copy

`Inv` at a control point after a scalar, rebuilt for the model state after a string from the
state before it: the copy wrote `x2`, `x4`, `x5`, `x10 … x15`, `v0 … v3`, `v25`, the tape and the
string buffer.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte)
open SimdJson.Proofs.NeonSteps (lane8)

theorem inv_string {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ σ' : S}
    {d d' : Data} {s0 s' : State}
    (hcont : AfterScalar cont) (hinv : Inv base c entry cont σ d s0)
    (hok' : StateOk c (inputOf c.input) cont σ')
    (hpc' : s'.pc = s0.pc) (hrun' : s'.status = .Running) (hsp' : s'.sp = s0.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x5, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s0.readReg64 r)
    (hv : ∀ i : BitVec 5, 4 ≤ i.toNat → i ≠ 25#5 → s'.readVReg128 i = s0.readVReg128 i)
    (hx2 : s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ'.k))
    (hx4 : s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ'.tape.size))
    (hx5 : s'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 σ'.str.size)
    (hv25 : σ'.ctrl = true ↔ ∃ i : Fin 16, (lane8 (s'.readVReg128 25#5) i).toNat < 0x20)
    (hsized : d'.WellSized c)
    (htape : ∀ i (h : i < σ'.tape.size), 1 ≤ i → d'.tape i = (σ'.tape[i]).toBitVec)
    (hstr : ∀ i (h : i < σ'.str.size), d'.str[i]? = some (σ'.str[i]).toBitVec)
    (hscope : σ'.scope = σ.scope) (hcount : σ'.count = σ.count) (hbs : σ'.bs = σ.bs) :
    Inv base c entry cont σ' d' s' := by
  have k : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x5, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s0.readReg64 r := hregs
  have hvv : ∀ i : BitVec 5, 16 ≤ i.toNat → i.toNat ≤ 24 → s'.readVReg128 i = s0.readVReg128 i :=
    fun i h1 h2 => hv i (by omega) (by intro h; subst h; simp at h2)
  refine
    { ok := hok', sized := hsized, pc := hpc'.trans hinv.pc, running := hrun',
      sp := hsp'.trans hinv.sp, sp_aligned := hinv.sp_aligned,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (hv i (by omega) (by intro h; subst h; simp at h2)).trans
        (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := hx2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := hx4, x5 := hx5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := by rw [k .x16 (by simp), hinv.x16, hscope],
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp), hbs]; exact hinv.x8,
      x29 := by rw [k .x29 (by simp), hinv.x29, hcount],
      v25 := hv25,
      x9 := fun p hp => by rcases hcont with h | h | h <;> subst h <;> simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (hvv _ (by decide) (by decide)).trans hinv.v16,
      v17 := (hvv _ (by decide) (by decide)).trans hinv.v17,
      v18 := (hvv _ (by decide) (by decide)).trans hinv.v18,
      v19 := (hvv _ (by decide) (by decide)).trans hinv.v19,
      v20 := (hvv _ (by decide) (by decide)).trans hinv.v20,
      v21 := (hvv _ (by decide) (by decide)).trans hinv.v21,
      v22 := (hvv _ (by decide) (by decide)).trans hinv.v22,
      v23 := (hvv _ (by decide) (by decide)).trans hinv.v23,
      v24 := (hvv _ (by decide) (by decide)).trans hinv.v24,
      tape := htape, str := hstr }

end SimdJson.Stage2
