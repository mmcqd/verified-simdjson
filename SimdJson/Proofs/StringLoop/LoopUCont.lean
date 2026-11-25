import SimdJson.Proofs.StringLoop.LoopSeg

/-!
# The escape loop: after a `\uXXXX` (and its look-ahead), back into the loop
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn isBsU)

/-- The two exits of the look-ahead at the cursor `j`, from a state `S0` at the look-ahead. -/
theorem sl_u_cont (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S0 : State) (D : Data) (j : Nat) (out : List UInt8) (cf : Bool)
    (hkv : KeepsV sl_W sl_V X.Sref S0)
    (h11 : S0.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q)
    (h12 : S0.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 j)
    (h13 : S0.readReg64 .x13 = X.c.tables + 768#64)
    (h14 : S0.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length))
    (hv25 : Low (S0.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true)
    (hmem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D)
    (hj : j ≤ X.q) (hlen : out.length + X.p + 1 ≤ j) (hquote : numRd X.c X.q = 0x22)
    (hfuel : X.q + 2 - j ≤ f)
    (hres : (if isBsU (numRd X.c) j then slowU (inputOf X.c.input) (numRd X.c) X.q f j out cf
      else slowSeg (inputOf X.c.input) (numRd X.c) X.q f j (firstBackslash (inputOf X.c.input) j) out cf) = X.R)
    (hin : (if isBsU (numRd X.c) j then slowUIn (inputOf X.c.input) (numRd X.c) X.q f j
      else slowSegIn (inputOf X.c.input) (numRd X.c) X.q f j (firstBackslash (inputOf X.c.input) j)) = true) :
    (isBsU (numRd X.c) j = true → ∀ S' : State, S'.pc = X.base + 0x1b28#64 → Keeps [.x2, .x10] S0 S' →
      SepWP (machineCode X.base) (returnAddress X.entry) S' (LiveMemory X.base X.c X.entry D)
        (FinalPost X.c X.entry X.r)) ∧
    (isBsU (numRd X.c) j = false → ∀ S' : State, S'.pc = X.base + 0x1ab8#64 → Keeps [.x2, .x10] S0 S' →
      SepWP (machineCode X.base) (returnAddress X.entry) S' (LiveMemory X.base X.c X.entry D)
        (FinalPost X.c X.entry X.r)) := by
  have hqs := hX.qs
  constructor
  · intro hb S' hpc hK
    rw [if_pos hb] at hres hin
    have hj2 : j + 2 ≤ X.q := by
      unfold isBsU at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      have h1 : j ≠ X.q := by intro h; rw [← h, hb.1] at hquote; exact absurd hquote (by decide)
      have h2 : j + 1 ≠ X.q := by intro h; rw [← h, hb.2] at hquote; exact absurd hquote (by decide)
      omega
    exact ihU S' D j out cf ⟨hpc, sl_kv_k hkv hK (by simp), by rw [hK.2.2.1 _ (by simp)]; exact h11,
      by rw [hK.2.2.1 _ (by simp)]; exact h12, by rw [hK.2.2.1 _ (by simp)]; exact h13,
      by rw [hK.2.2.1 _ (by simp)]; exact h14, by rw [hK.2.2.2]; exact hv25, hmem, hj2, hlen, hquote,
      hin, by omega, hres⟩
  · intro hb S' hpc hK
    rw [if_neg (by simp [hb])] at hres hin
    have hkv' := sl_kv_k hkv hK (by simp)
    refine sl_find_at X.base X.c X.entry D S' j hX.wf hpc hK.1 (by rw [hK.2.2.1 _ (by simp)]; exact h12)
      (by rw [hkv'.2.2.1 _ (by simp)]; exact hX.x0) (by rw [hkv'.2.2.1 _ (by simp)]; exact hX.x1)
      (by rw [hkv'.2.2.1 _ (by simp)]; exact hX.x6) (by omega) ?_
    intro S2 hpc2 hK2 hF
    exact ihS S2 D j _ out cf ⟨hpc2, sl_kv_k hkv' hK2 (by simp),
      by rw [hK2.2.2.1 _ (by simp), hK.2.2.1 _ (by simp)]; exact h11,
      by rw [hK2.2.2.1 _ (by simp), hK.2.2.1 _ (by simp)]; exact h12,
      by rw [hK2.2.2.1 _ (by simp), hK.2.2.1 _ (by simp)]; exact h14, hF,
      by rw [hK2.2.2.2, hK.2.2.2]; exact hv25, hmem, sl_fb_ge X.c j (by omega), hj, hlen,
      Or.inl hquote, hin, hfuel, hres⟩

end SimdJson.Stage2
