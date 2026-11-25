import SimdJson.Proofs.StringLoop.LoopUEnc

/-!
# The escape loop: one step from `.Lu_u_loop`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn isBsU)
open SimdJson.Spec (utf8Encode hex4)

theorem sl_hex4_ne {a b c d : UInt8} {u : Nat} (h : hex4 a b c d = some u) :
    a ≠ 0x22 ∧ b ≠ 0x22 ∧ c ≠ 0x22 ∧ d ≠ 0x22 := by
  refine ⟨fun ha => ?_, fun hb => ?_, fun hc => ?_, fun hd => ?_⟩ <;>
  · rw [SimdJson.Proofs.SlowString.hex4_none (by simp_all)] at h; exact absurd h (by simp)

/-- The surrogate path from `0x1bc0` (high surrogate `u`, cursor already at `i + 6`). -/
theorem sl_u_surr (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S : State) (D : Data) (u i : Nat) (out : List UInt8) (cf : Bool)
    (hpc : S.pc = X.base + 0x1bc0#64) (hkv : KeepsV sl_W sl_V X.Sref S)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 (u - 0xD800))
    (h11 : S.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q)
    (h12 : S.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 (i + 6))
    (h13 : S.readReg64 .x13 = X.c.tables + 768#64)
    (h14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length))
    (hv25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true)
    (hmem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D)
    (hu1 : 0xD800 ≤ u) (hu2 : u < 0xE000)
    (hi6 : i + 6 ≤ X.q) (hlen : out.length + X.p + 1 ≤ i) (hquote : numRd X.c X.q = 0x22)
    (hfuel : X.q + 1 - i ≤ f + 1)
    (hres : (if 0xDC00 ≤ u then none
      else if !isBsU (numRd X.c) (i + 6) then none
      else match hex4 (numRd X.c (i + 8)) (numRd X.c (i + 9)) (numRd X.c (i + 10)) (numRd X.c (i + 11)) with
        | none => none
        | some low =>
          if 0xDC00 ≤ low && low < 0xE000 then
            if isBsU (numRd X.c) (i + 12) then slowU (inputOf X.c.input) (numRd X.c) X.q f (i + 12)
              (out ++ utf8Encode (0x10000 + (u - 0xD800) * 0x400 + (low - 0xDC00))) cf
            else slowSeg (inputOf X.c.input) (numRd X.c) X.q f (i + 12)
              (firstBackslash (inputOf X.c.input) (i + 12))
              (out ++ utf8Encode (0x10000 + (u - 0xD800) * 0x400 + (low - 0xDC00))) cf
          else none) = X.R)
    (hin : (if 0xDC00 ≤ u then true
      else if !isBsU (numRd X.c) (i + 6) then true
      else match hex4 (numRd X.c (i + 8)) (numRd X.c (i + 9)) (numRd X.c (i + 10)) (numRd X.c (i + 11)) with
        | none => true
        | some low =>
          if 0xDC00 ≤ low && low < 0xE000 then
            if isBsU (numRd X.c) (i + 12) then slowUIn (inputOf X.c.input) (numRd X.c) X.q f (i + 12)
            else slowSegIn (inputOf X.c.input) (numRd X.c) X.q f (i + 12) (firstBackslash (inputOf X.c.input) (i + 12))
          else true) = true) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  have hwf := hX.wf
  have hqs := hX.qs
  have hdl : D.str.length = 3 * X.c.input.size + 64 := hmem.sized.str
  have hroom := hX.room
  have hpq := hX.pq
  unfold Run
  refine sl_sur X.base X.c X.entry D S (u - 0xD800) (i + 6) hwf hpc hkv.1 h10 h12 (by omega) (by omega) ?_ ?_
  · intro hc S1 hpc1 hK1
    have hR : X.R = none := by
      rw [← hres]
      by_cases h : 0xDC00 ≤ u
      · rw [if_pos h]
      · rw [if_neg h]; rcases hc with hc | hc
        · omega
        · rw [if_pos (by simp [hc])]
    exact sl_fail hX (sl_kv_kv hkv hK1 (by simp) (by simp)) hpc1 hmem.sized hR
  · intro hh hb S1 hpc1 hK1 hv2
    rw [if_neg (by omega), if_neg (by simp [hb])] at hres hin
    have hK1' := sl_kv_kv hkv hK1 (by simp) (by simp)
    have hq8 : i + 8 ≤ X.q := by
      unfold isBsU at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      have h1 : i + 6 ≠ X.q := by intro h; rw [← h, hb.1] at hquote; exact absurd hquote (by decide)
      have h2 : i + 6 + 1 ≠ X.q := by intro h; rw [← h, hb.2] at hquote; exact absurd hquote (by decide)
      omega
    refine sl_hex4_b X.base X.c X.entry D S1 (i + 6) hwf hpc1 hK1.1
      (by rw [hK1.2.2.1 _ (by simp)]; exact h12) (by rw [hK1.2.2.1 _ (by simp)]; exact h13) (by omega) ?_ ?_
    · intro hn S2 hpc2 hK2
      rw [show i + 6 + 2 = i + 8 from rfl, show i + 6 + 3 = i + 9 from rfl, show i + 6 + 4 = i + 10 from rfl,
        show i + 6 + 5 = i + 11 from rfl] at hn
      rw [hn] at hres
      exact sl_fail hX (sl_kv_k hK1' hK2 (by simp)) hpc2 hmem.sized hres.symm
    · intro lo hlo S2 hpc2 hK2 h9 hlo64
      rw [show i + 6 + 2 = i + 8 from rfl, show i + 6 + 3 = i + 9 from rfl, show i + 6 + 4 = i + 10 from rfl,
        show i + 6 + 5 = i + 11 from rfl] at hlo
      rw [hlo] at hres hin
      dsimp only at hres hin
      obtain ⟨n1, n2, n3, n4⟩ := sl_hex4_ne hlo
      have hq12 : i + 12 ≤ X.q := by
        have : i + 8 ≠ X.q := fun h => n1 (by rw [h]; exact hquote)
        have : i + 9 ≠ X.q := fun h => n2 (by rw [h]; exact hquote)
        have : i + 10 ≠ X.q := fun h => n3 (by rw [h]; exact hquote)
        have : i + 11 ≠ X.q := fun h => n4 (by rw [h]; exact hquote)
        omega
      have hK2' := sl_kv_k hK1' hK2 (by simp)
      refine sl_sur2 X.base X.c X.entry D S2 (u - 0xD800) lo (i + 6) _ hpc2 hK2.1 h9
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h12)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h14)
        (by rw [hK2.2.2.2]; exact hv2) hh hlo64 (by omega) ?_ ?_
      · intro hc S3 hpc3 hK3
        rw [if_neg (by simpa using hc)] at hres
        exact sl_fail hX (sl_kv_k hK2' hK3 (by simp)) hpc3 hmem.sized hres.symm
      · intro hl1 hl2 D' S3 hext hk hpc3 hK3 h12' h14'
        rw [if_pos (by simp [hl1, hl2])] at hres hin
        have hK3' := sl_kv_k hK2' hK3 (by simp)
        have hc := sl_u_cont X hX f ihS ihU S3 D' (i + 12) _ cf hK3'
          (by rw [hK3.2.2.1 _ (by simp), hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h11) h12'
          (by rw [hK3.2.2.1 _ (by simp), hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h13)
          (by rw [h14', List.length_append, hk, Nat.add_assoc])
          (by rw [hK3.2.2.2, hK2.2.2.2, hK1.2.2.2 _ (by decide)]; exact hv25)
          (sl_mem_ext hmem hext) hq12 (by simp [hk]; omega) hquote (by omega) hres hin
        exact sl_look_1c70 X.base X.c X.entry D' S3 (i + 12) hwf hpc3 hK3.1 h12' (by omega) hc.1 hc.2

/-- **One step from `.Lu_u_loop`** (fuel `f + 1`), given the loop at fuel `f`. -/
theorem sl_u_step (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S : State) (D : Data) (i : Nat) (out : List UInt8) (cf : Bool)
    (H : sl_UInv X (f + 1) S D i out cf) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  have hwf := hX.wf
  have hqs := hX.qs
  have hres := H.res
  have hin := H.inb
  have hiq := H.iq
  have hlen := H.len
  have hfu := H.hfuel
  have hquote := H.quote
  rw [slowU] at hres
  rw [slowUIn] at hin
  unfold Run
  refine sl_hex4_a X.base X.c X.entry D S i hwf H.pc H.kv.1 H.x12 H.x13 (by omega) ?_ ?_
  · intro hn S1 hpc1 hK1
    rw [hn] at hres
    exact sl_fail hX (sl_kv_k H.kv hK1 (by simp)) hpc1 H.mem.sized hres.symm
  · intro u hu S1 hpc1 hK1 h9 hu64
    rw [hu] at hres hin
    dsimp only at hres hin
    obtain ⟨n1, n2, n3, n4⟩ := sl_hex4_ne hu
    have hq6 : i + 6 ≤ X.q := by
      have : i + 2 ≠ X.q := fun h => n1 (by rw [h]; exact hquote)
      have : i + 3 ≠ X.q := fun h => n2 (by rw [h]; exact hquote)
      have : i + 4 ≠ X.q := fun h => n3 (by rw [h]; exact hquote)
      have : i + 5 ≠ X.q := fun h => n4 (by rw [h]; exact hquote)
      omega
    have hK1' := sl_kv_k H.kv hK1 (by simp)
    refine sl_udisp X.base X.c S1 u i hpc1 hK1.1 h9 (by rw [hK1.2.2.1 _ (by simp)]; exact H.x12) hu64 ?_ ?_ ?_
    · intro hs1 hs2 S2 hpc2 hK2 h12' h10'
      rw [if_pos (by simp [hs1, hs2])] at hres hin
      have hK2' := sl_kv_k hK1' hK2 (by simp)
      exact sl_u_surr X hX f ihS ihU S2 D u i out cf hpc2 hK2' h10'
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x11) h12'
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x13)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x14)
        (by rw [hK2.2.2.2, hK1.2.2.2]; exact H.v25) H.mem hs1 hs2 hq6 hlen hquote hfu hres hin
    · intro h8 S2 hpc2 hK2 h12'
      rw [if_neg (by simp; omega)] at hres hin
      have hK2' := sl_kv_k hK1' hK2 (by simp)
      exact sl_u_enc X hX f ihS ihU S2 D u (i + 6) out cf (Or.inl ⟨hpc2, h8⟩) hK2'
        (by rw [hK2.2.2.1 _ (by simp)]; exact h9)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x11) h12'
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x13)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x14)
        (by rw [hK2.2.2.2, hK1.2.2.2]; exact H.v25) H.mem hq6 (by omega) hquote (by omega) hres hin
    · intro h8 hs S2 hpc2 hK2 h12'
      rw [if_neg (by simp; omega)] at hres hin
      have hK2' := sl_kv_k hK1' hK2 (by simp)
      exact sl_u_enc X hX f ihS ihU S2 D u (i + 6) out cf (Or.inr ⟨hpc2, h8, hu64⟩) hK2'
        (by rw [hK2.2.2.1 _ (by simp)]; exact h9)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x11) h12'
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x13)
        (by rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x14)
        (by rw [hK2.2.2.2, hK1.2.2.2]; exact H.v25) H.mem hq6 (by omega) hquote (by omega) hres hin

/-- **The escape loop**, by induction on the fuel: every loop state finishes as `R` says. -/
theorem sl_loop (X : sl_Ctx) (hX : sl_Ok X) : ∀ f,
    (∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D)) ∧
    (∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D)) := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun S D i b out cf H => ?_, fun S D i out cf H => ?_⟩
    · have := H.hfuel; have := H.iq; omega
    · have := H.hfuel; have := H.iq; omega
  | succ f ih =>
    exact ⟨fun S D i b out cf H => sl_seg_step X hX f ih.1 ih.2 S D i b out cf H,
      fun S D i out cf H => sl_u_step X hX f ih.1 ih.2 S D i out cf H⟩

end SimdJson.Stage2
