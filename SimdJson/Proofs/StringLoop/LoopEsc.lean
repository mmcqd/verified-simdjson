import SimdJson.Proofs.StringLoop.Inv

/-!
# The escape loop: from `0x1a78` (an escape at the cursor `b`) to the next loop state
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn)
open SimdJson.Format.Stage2Tables (escapeMap)

theorem sl_fb_ge (c : Call) (i : Nat) (hi : i ≤ c.input.size) : i ≤ firstBackslash (inputOf c.input) i :=
  (SimdJson.Proofs.ModelCorrect.fb_le (inputOf c.input) _ i (Nat.le_refl _) hi).1

theorem sl_fb_le (c : Call) (i : Nat) (hi : i ≤ c.input.size) :
    firstBackslash (inputOf c.input) i ≤ c.input.size :=
  (SimdJson.Proofs.ModelCorrect.fb_le (inputOf c.input) _ i (Nat.le_refl _) hi).2

theorem sl_u8_ofNat (m : Nat) : (UInt8.ofNat m).toBitVec = BitVec.ofNat 8 m := by
  simp [UInt8.ofNat, UInt8.toBitVec]

theorem sl_found_lt {c : Call} {b : Nat} {x8 x9 : BitVec 64} (h : sl_Found c b x8 x9) (hb : b < c.input.size) :
    x8 = BitVec.ofNat 64 b ∧ sl_X9 c.input b x9 := by
  rcases h with ⟨_, h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, h2⟩
  · omega

theorem sl_found_le {c : Call} {b : Nat} {x8 x9 : BitVec 64} (h : sl_Found c b x8 x9) : b ≤ c.input.size := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- **An escape at `b`** (`0x1a78`, with `x8 = b`, `x9` its bitmap word): a simple escape, `\u`, or
    a rejection, continuing as the model's `slowSeg` does after copying up to `b`. -/
theorem sl_esc_branch (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S : State) (D : Data) (b : Nat) (out : List UInt8) (cf : Bool)
    (hpc : S.pc = X.base + 0x1a78#64) (hkv : KeepsV sl_W sl_V X.Sref S)
    (h11 : S.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q)
    (h12 : S.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 b)
    (h14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length))
    (h8 : S.readReg64 .x8 = BitVec.ofNat 64 b) (h9 : sl_X9 X.c.input b (S.readReg64 .x9))
    (hv25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true)
    (hmem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D)
    (hbq : b < X.q) (hlen : out.length + X.p + 1 ≤ b) (hquote : numRd X.c X.q = 0x22)
    (hfuel : X.q + 1 - b ≤ f)
    (hres : (if 1 < escapeMap (numRd X.c (b + 1)).toNat then
        slowSeg (inputOf X.c.input) (numRd X.c) X.q f (b + 2) (firstBackslash (inputOf X.c.input) (b + 2))
          (out ++ [UInt8.ofNat (escapeMap (numRd X.c (b + 1)).toNat)]) cf
      else if escapeMap (numRd X.c (b + 1)).toNat == 0 then none
      else slowU (inputOf X.c.input) (numRd X.c) X.q f b out cf) = X.R)
    (hin : (if 1 < escapeMap (numRd X.c (b + 1)).toNat then
        slowSegIn (inputOf X.c.input) (numRd X.c) X.q f (b + 2) (firstBackslash (inputOf X.c.input) (b + 2))
      else if escapeMap (numRd X.c (b + 1)).toNat == 0 then true
      else slowUIn (inputOf X.c.input) (numRd X.c) X.q f b) = true) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  have hwf := hX.wf
  have hqs := hX.qs
  have hsz := hwf.size_lt_2GiB
  have hdl : D.str.length = 3 * X.c.input.size + 64 := hmem.sized.str
  have hroom := hX.room
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  unfold Run
  refine sl_esc_head X.base X.c X.entry D S b hwf hpc hkv.1 h12
    (by rw [hkv.2.2.1 _ (by simp)]; exact hX.x7) (by omega) ?_ ?_
  · intro hm S1 hpc1 hK1 h15
    rw [if_pos hm] at hres hin
    generalize hM : escapeMap (numRd X.c (b + 1)).toNat = m at hm hres hin h15
    have hm256 : m < 256 := by
      rw [← hM]; unfold escapeMap; repeat' split
      all_goals omega
    have hK1' := sl_kv_k hkv hK1 (by simp)
    have hin' := hin
    simp only [slowSegIn, Bool.and_eq_true, decide_eq_true_eq] at hin'
    have hb2 : b + 2 ≤ X.q := hin'.1
    have hfb1 := sl_fb_ge X.c (b + 2) (by omega)
    have hfb2 := sl_fb_le X.c (b + 2) (by omega)
    have hmem' : sl_Mem X.c X.σstr (out ++ [UInt8.ofNat m]) X.T0 X.sp0 X.sp1
        { D with str := ByteSlice.write8 D.str (X.σstr.size + 4 + out.length) (BitVec.ofNat 8 m) } :=
      sl_mem_ext hmem (sl_ext_write8 D _ _ _ (sl_u8_ofNat m).symm (by omega))
    have e14 : X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length + 1) =
        X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + (out ++ [UInt8.ofNat m]).length) := by
      simp only [List.length_append, List.length_singleton]; rfl
    have hfin : ∀ (S3 : State), S3.pc = X.base + 0x1a14#64 → KeepsV sl_W sl_V X.Sref S3 →
        S3.readReg64 .x11 = S.readReg64 .x11 → S3.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 (b + 2) →
        S3.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length + 1) →
        S3.readVReg128 25#5 = S.readVReg128 25#5 →
        sl_Found X.c (firstBackslash (inputOf X.c.input) (b + 2)) (S3.readReg64 .x8) (S3.readReg64 .x9) →
        Run X.base X.c X.entry X.r S3 (LiveMemory X.base X.c X.entry
          { D with str := ByteSlice.write8 D.str (X.σstr.size + 4 + out.length) (BitVec.ofNat 8 m) }) := by
      intro S3 hpc3 hkv3 h11' h12' h14' hv' hF
      refine ihS S3 _ (b + 2) _ (out ++ [UInt8.ofNat m]) cf ⟨hpc3, hkv3, by rw [h11', h11], h12',
        by rw [h14', e14], hF, by rw [hv']; exact hv25, hmem', hfb1, hb2, by simp; omega,
        Or.inl hquote, hin, by omega, hres⟩
    refine sl_simple X.base X.c X.entry D S1 b _ m (S.readReg64 .x9) hwf hpc1 hK1.1
      (by rw [hK1.2.2.1 _ (by simp)]; exact h14) h15 hm256
      (by rw [hK1.2.2.1 _ (by simp)]; exact h12) (by rw [hK1.2.2.1 _ (by simp)]; exact h8)
      (by rw [hK1.2.2.1 _ (by simp)]) h9 (by omega) (by omega) ?_ ?_
    · intro S2 hpc2 hK2 h12' h14'
      have hK2' := sl_kv_k hK1' hK2 (by simp)
      refine sl_find_at X.base X.c X.entry _ S2 (b + 2) hwf hpc2 hK2.1 h12'
        (by rw [hK2'.2.2.1 _ (by simp)]; exact hX.x0) (by rw [hK2'.2.2.1 _ (by simp)]; exact hX.x1)
        (by rw [hK2'.2.2.1 _ (by simp)]; exact hX.x6) (by omega) ?_
      intro S3 hpc3 hK3 hF
      refine hfin S3 hpc3 (sl_kv_k hK2' hK3 (by simp)) ?_ ?_ ?_ ?_ hF
      · rw [hK3.2.2.1 _ (by simp), hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]
      · rw [hK3.2.2.1 _ (by simp)]; exact h12'
      · rw [hK3.2.2.1 _ (by simp)]; exact h14'
      · rw [hK3.2.2.2, hK2.2.2.2, hK1.2.2.2]
    · intro S2 hpc2 hK2 h12' h14' hF
      refine hfin S2 hpc2 (sl_kv_k hK1' hK2 (by simp)) ?_ h12' h14' ?_ hF
      · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]
      · rw [hK2.2.2.2, hK1.2.2.2]
  · intro hm S1 hpc1 hK1 h15
    rw [if_neg (by omega)] at hres hin
    have hK1' := sl_kv_k hkv hK1 (by simp)
    refine sl_special X.base X.c S1 _ hpc1 hK1.1 h15 (by rw [hK1'.2.2.1 _ (by simp)]; exact hX.x7) hm ?_ ?_
    · intro h0 S2 hpc2 hK2
      rw [if_pos (by simp [h0])] at hres
      exact sl_fail hX (sl_kv_k hK1' hK2 (by simp)) hpc2 hmem.sized hres.symm
    · intro h1 S2 hpc2 hK2 h13
      rw [if_neg (by simp [h1])] at hres hin
      have hu := SimdJson.Proofs.SlowString.esc_one_u (y := numRd X.c (b + 1)) (by omega) (by omega)
      have hb1 : b + 1 ≠ X.q := by intro h; rw [← h, hu] at hquote; exact absurd hquote (by decide)
      refine ihU S2 D b out cf ⟨hpc2, sl_kv_k hK1' hK2 (by simp), ?_, ?_, h13, ?_, ?_, hmem, by omega,
        hlen, hquote, hin, by omega, hres⟩
      · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h11
      · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h12
      · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h14
      · rw [hK2.2.2.2, hK1.2.2.2]; exact hv25

end SimdJson.Stage2
