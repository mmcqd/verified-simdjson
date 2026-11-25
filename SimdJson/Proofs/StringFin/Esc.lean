import SimdJson.Proofs.StringFin.Model

/-!
# `.Lstring_slow`, escape path: the whole path from `0x19ec`

The entry (`sf_head_steps`), `.Lu_find_from` (`sl_find`), the loop (`sl_loop`) for the context
`X` with `R = slowString …`, and `.Lu_done` (`sf_exit`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts stringAt pushString firstBackslash
  slowString unescape SlowStringCorrectStatement SlowStringBoundedStatement)
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Proofs.NeonSteps (lane8)

/-- The loop's starting state, from the state after `.Lu_find_from`. -/
theorem sf_seg_start (X : sl_Ctx) (σstr : Array UInt8) (S1 S2 : State) (D : Data) (b : Nat)
    (hσ : X.σstr = σstr)
    (hpc2 : S2.pc = X.base + 0x1a14#64) (hK0 : KeepsV sl_W sl_V X.Sref S1)
    (hK2 : Keeps [.x2, .x8, .x9, .x10, .x13, .x15] S1 S2)
    (hfound : sl_Found X.c b (S2.readReg64 .x8) (S2.readReg64 .x9))
    (h11 : S1.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q)
    (h12 : S1.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 (X.p + 1))
    (h14 : S1.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 σstr.size + 4#64)
    (hv25 : Low (S1.readVReg128 25#5) ↔ X.ctrl0 = true)
    (hmem : sl_Mem X.c X.σstr [] X.T0 X.sp0 X.sp1 D)
    (hib : X.p + 1 ≤ b) (hpq : X.p < X.q) (hqs : X.q < X.c.input.size)
    (hquote : numRd X.c X.q = 0x22 ∨ X.q ≤ b)
    (hinb : SimdJson.Model.Stage2.slowSegIn (inputOf X.c.input) (numRd X.c) X.q
      (2 * X.c.input.size + 8) (X.p + 1) b = true)
    (hres : SimdJson.Model.Stage2.slowSeg (inputOf X.c.input) (numRd X.c) X.q
      (2 * X.c.input.size + 8) (X.p + 1) b [] false = X.R) :
    sl_SegInv X (2 * X.c.input.size + 8) S2 D (X.p + 1) b [] false := by
  subst hσ
  refine
    { pc := hpc2
      kv := sl_kv_k hK0 hK2 (by intro r hr; simp at hr; rcases hr with h | h | h | h | h | h <;> subst h <;> simp)
      x11 := by rw [hK2.2.2.1 _ (by simp)]; exact h11
      x12 := by rw [hK2.2.2.1 _ (by simp)]; exact h12
      x14 := by rw [hK2.2.2.1 _ (by simp), h14]; simp only [List.length_nil, Nat.add_zero]; exact ofs _ _ 4
      found := hfound
      v25 := by rw [hK2.2.2.2, hv25]; simp
      mem := hmem
      ib := hib
      iq := by omega
      len := by simp
      quote := hquote
      inb := hinb
      hfuel := by omega
      res := hres }

end SimdJson.Stage2
