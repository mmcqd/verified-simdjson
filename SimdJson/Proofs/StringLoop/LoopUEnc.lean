import SimdJson.Proofs.StringLoop.LoopUCont

/-!
# The escape loop: a non-surrogate `\uXXXX`, from the store to the next loop state
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn isBsU)
open SimdJson.Spec (utf8Encode)

/-- From `0x1c84` (`u < 0x800`) or `0x1b84` (`0x800 ≤ u`, not a surrogate), with the cursor already
    at `j = i + 6`. -/
theorem sl_u_enc (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S : State) (D : Data) (u j : Nat) (out : List UInt8) (cf : Bool)
    (hpc : S.pc = X.base + 0x1c84#64 ∧ u < 0x800 ∨ S.pc = X.base + 0x1b84#64 ∧ 0x800 ≤ u ∧ u < 0x10000)
    (hkv : KeepsV sl_W sl_V X.Sref S)
    (h9 : S.readReg64 .x9 = BitVec.ofNat 64 u)
    (h11 : S.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q)
    (h12 : S.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 j)
    (h13 : S.readReg64 .x13 = X.c.tables + 768#64)
    (h14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length))
    (hv25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true)
    (hmem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D)
    (hj : j ≤ X.q) (hlen : out.length + X.p + 1 + 6 ≤ j) (hquote : numRd X.c X.q = 0x22)
    (hfuel : X.q + 2 - j ≤ f)
    (hres : (if isBsU (numRd X.c) j then slowU (inputOf X.c.input) (numRd X.c) X.q f j (out ++ utf8Encode u) cf
      else slowSeg (inputOf X.c.input) (numRd X.c) X.q f j (firstBackslash (inputOf X.c.input) j)
        (out ++ utf8Encode u) cf) = X.R)
    (hin : (if isBsU (numRd X.c) j then slowUIn (inputOf X.c.input) (numRd X.c) X.q f j
      else slowSegIn (inputOf X.c.input) (numRd X.c) X.q f j (firstBackslash (inputOf X.c.input) j)) = true) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  have hwf := hX.wf
  have hqs := hX.qs
  have hdl : D.str.length = 3 * X.c.input.size + 64 := hmem.sized.str
  have hroom := hX.room
  have hpq := hX.pq
  have hj64 : j + 2 ≤ X.c.input.size + 64 := by omega
  have hcont : ∀ (D' : Data) (S0 : State) (k : Nat), sl_Ext D D' (X.σstr.size + 4 + out.length) (utf8Encode u) →
      (utf8Encode u).length = k → KeepsV sl_W sl_V X.Sref S0 →
      S0.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q → S0.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 j →
      S0.readReg64 .x13 = X.c.tables + 768#64 →
      S0.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length + k) →
      S0.readVReg128 25#5 = S.readVReg128 25#5 → k ≤ 4 →
      (isBsU (numRd X.c) j = true → ∀ S' : State, S'.pc = X.base + 0x1b28#64 → Keeps [.x2, .x10] S0 S' →
        SepWP (machineCode X.base) (returnAddress X.entry) S' (LiveMemory X.base X.c X.entry D')
          (FinalPost X.c X.entry X.r)) ∧
      (isBsU (numRd X.c) j = false → ∀ S' : State, S'.pc = X.base + 0x1ab8#64 → Keeps [.x2, .x10] S0 S' →
        SepWP (machineCode X.base) (returnAddress X.entry) S' (LiveMemory X.base X.c X.entry D')
          (FinalPost X.c X.entry X.r)) := by
    intro D' S0 k hext hk hkv0 h11' h12' h13' h14' hv' hk4
    exact sl_u_cont X hX f ihS ihU S0 D' j (out ++ utf8Encode u) cf hkv0 h11' h12' h13'
      (by rw [h14']; simp [hk, Nat.add_assoc]) (by rw [hv']; exact hv25) (sl_mem_ext hmem hext) hj
      (by simp; omega) hquote hfuel hres hin
  unfold Run
  rcases hpc with ⟨hpc, hu⟩ | ⟨hpc, hu1, hu2⟩
  · refine sl_u12 X.base X.c X.entry D S u _ hpc hkv.1 h9 h14 hu (by omega) ?_ ?_
    · intro D' S0 hext hk hpc0 hK0 h14'
      have hc := hcont D' S0 1 hext hk (sl_kv_k hkv hK0 (by simp)) (by rw [hK0.2.2.1 _ (by simp)]; exact h11)
        (by rw [hK0.2.2.1 _ (by simp)]; exact h12) (by rw [hK0.2.2.1 _ (by simp)]; exact h13) h14'
        (by rw [hK0.2.2.2]) (by omega)
      exact sl_look_1c90 X.base X.c X.entry D' S0 j hwf hpc0 hK0.1 (by rw [hK0.2.2.1 _ (by simp)]; exact h12)
        hj64 hc.1 hc.2
    · intro D' S0 hext hk hpc0 hK0 h14'
      have hc := hcont D' S0 2 hext hk (sl_kv_k hkv hK0 (by simp)) (by rw [hK0.2.2.1 _ (by simp)]; exact h11)
        (by rw [hK0.2.2.1 _ (by simp)]; exact h12) (by rw [hK0.2.2.1 _ (by simp)]; exact h13) h14'
        (by rw [hK0.2.2.2]) (by omega)
      exact sl_look_1cbc X.base X.c X.entry D' S0 j hwf hpc0 hK0.1 (by rw [hK0.2.2.1 _ (by simp)]; exact h12)
        hj64 hc.1 hc.2
  · refine sl_u3 X.base X.c X.entry D S u _ hpc hkv.1 h9 h14 hu1 hu2 (by omega) ?_
    intro D' S0 hext hk hpc0 hK0 h14'
    have hc := hcont D' S0 3 hext hk (sl_kv_k hkv hK0 (by simp)) (by rw [hK0.2.2.1 _ (by simp)]; exact h11)
      (by rw [hK0.2.2.1 _ (by simp)]; exact h12) (by rw [hK0.2.2.1 _ (by simp)]; exact h13) h14'
      (by rw [hK0.2.2.2]) (by omega)
    exact sl_look_1bac X.base X.c X.entry D' S0 j hwf hpc0 hK0.1 (by rw [hK0.2.2.1 _ (by simp)]; exact h12)
      hj64 hc.1 hc.2

end SimdJson.Stage2
