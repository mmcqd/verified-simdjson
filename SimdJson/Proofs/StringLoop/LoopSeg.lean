import SimdJson.Proofs.StringLoop.LoopEsc

/-!
# The escape loop: one step from `.Lu_seg`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn)
open SimdJson.Format.Stage2Tables (escapeMap)

theorem sl_seg_unfold (inp : SimdJson.Model.Stage2.Input) (rd : Nat → UInt8) (q f i b : Nat)
    (out : List UInt8) (cf : Bool) :
    slowSeg inp rd q (f + 1) i b out cf =
      (let e := min b q
       let seg := (List.range (e - i)).map (fun k => rd (i + k))
       let i' := if i < e then e else i
       if q ≤ i' then some (out ++ seg, cf || seg.any (· < 0x20), b)
       else if 1 < escapeMap (rd (i' + 1)).toNat then
         slowSeg inp rd q f (i' + 2) (firstBackslash inp (i' + 2))
           (out ++ seg ++ [UInt8.ofNat (escapeMap (rd (i' + 1)).toNat)]) (cf || seg.any (· < 0x20))
       else if escapeMap (rd (i' + 1)).toNat == 0 then none
       else slowU inp rd q f i' (out ++ seg) (cf || seg.any (· < 0x20))) := by
  rw [slowSeg]
  by_cases h : i < min b q
  · simp only [if_pos h]
  · simp only [if_neg h, show min b q - i = 0 by omega, List.range_zero, List.map_nil]

theorem sl_inbuf_rd (c : Call) (j : Nat) : (inBuf c).getD j 0#8 = (numRd c j).toBitVec :=
  SimdJson.Stage2.NumMant.padByte_eq c j

theorem sl_any_iff (c : Call) (i n : Nat) :
    ((List.range n).map (fun k => numRd c (i + k))).any (· < 0x20) = true ↔
      ∃ t, t < n ∧ ((inBuf c).getD (i + t) 0#8).toNat < 0x20 := by
  simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp, decide_eq_true_eq,
    sl_inbuf_rd]
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by simpa [UInt8.lt_iff_toNat_lt] using h⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by simpa [UInt8.lt_iff_toNat_lt] using h⟩

/-- **One step from `.Lu_seg`** (fuel `f + 1`), given the loop at fuel `f`. -/
theorem sl_seg_step (X : sl_Ctx) (hX : sl_Ok X) (f : Nat)
    (ihS : ∀ S D i b out cf, sl_SegInv X f S D i b out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (ihU : ∀ S D i out cf, sl_UInv X f S D i out cf →
      Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D))
    (S : State) (D : Data) (i b : Nat) (out : List UInt8) (cf : Bool)
    (H : sl_SegInv X (f + 1) S D i b out cf) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  have hwf := hX.wf
  have hqs := hX.qs
  have hsz := hwf.size_lt_2GiB
  have hdl : D.str.length = 3 * X.c.input.size + 64 := H.mem.sized.str
  have hroom := hX.room
  have hres := H.res
  have hin := H.inb
  rw [sl_seg_unfold] at hres
  rw [slowSegIn] at hin
  dsimp only at hres hin
  have hblt := sl_found_le H.found
  obtain ⟨B, hB8, hBle, hBe⟩ : ∃ B, S.readReg64 .x8 = BitVec.ofNat 64 B ∧ B ≤ X.c.input.size + 127 ∧
      min B X.q = min b X.q := by
    rcases H.found with ⟨h1, h2, _⟩ | ⟨h1, h2, h3⟩
    · exact ⟨b, h2, by omega, rfl⟩
    · exact ⟨(S.readReg64 .x8).toNat, by simp, h3, by omega⟩
  have hlen := H.len
  have hib := H.ib
  have hiq := H.iq
  have hfu := H.hfuel
  refine sl_seg X.base X.c X.entry X.r hwf D S B X.q i (X.σstr.size + 4 + out.length) H.pc H.kv.1
    (by rw [H.kv.2.1, hX.sp]) (by rw [H.kv.2.2.1 _ (by simp)]; exact hX.x0) hB8 H.x11 H.x12 H.x14
    hBle hqs hiq (by rw [hdl]; omega) ?_
  intro S1 L' hpc1 hK1 h12' h14' hlow hL1 hL2
  rw [hBe] at h12' h14' hlow hL1 hL2
  generalize he : min b X.q = e at h12' h14' hlow hL1 hL2 hres hin
  have heq : e ≤ X.q := by omega
  have hmem1 := sl_mem_ext H.mem (sl_ext_blit D (inBuf X.c) (X.σstr.size + 4 + out.length) i L'
    ((List.range (e - i)).map (fun k => numRd X.c (i + k)))
    (fun t ht => by simp only [List.getElem_map, List.getElem_range]; rw [sl_inbuf_rd])
    (by simp; omega) (by omega))
  have hK1' := sl_kv_kv H.kv hK1 (by simp) (by simp)
  have hv1 : Low (S1.readVReg128 25#5) ↔ (X.ctrl0 || (cf ||
      ((List.range (e - i)).map (fun k => numRd X.c (i + k))).any (· < 0x20))) = true := by
    rw [hlow, H.v25, ← sl_any_iff]; simp only [Bool.or_eq_true, or_assoc]
  generalize hI : (if i < e then e else i) = i1 at h12' hres hin
  have hi1 : i1 ≤ X.q := by rw [← hI]; split <;> omega
  have hA : out.length + (e - i) + X.p + 1 ≤ i1 := by rw [← hI]; split <;> omega
  have hii : i ≤ i1 := by rw [← hI]; split <;> omega
  refine sl_at2 X.base X.c S1 i1 X.q hwf hpc1 hK1.1 (by rw [hK1.2.2.1 _ (by simp)]; exact H.x11) h12'
    hqs hi1 ?_ ?_
  · intro hq S2 hpc2 hK2
    rw [if_pos hq] at hres
    refine hX.some _ _ _ S2 _ hres.symm ⟨hpc2, sl_kv_k hK1' hK2 (by simp), ?_, ?_, ?_, hmem1, ?_⟩
    · rw [hK2.2.2.1 _ (by simp), h14']; simp [Nat.add_assoc]
    · rw [hK2.2.2.1 _ (by simp), hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]
      exact H.found
    · rw [hK2.2.2.2]; exact hv1
    · simp; omega
  · intro hq S2 hpc2 hK2
    rw [if_neg (by omega)] at hres
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    rw [if_neg (by omega)] at hin
    have hi1b : i1 = b := by rw [← hI] at hq ⊢; split at hq <;> split <;> omega
    subst hi1b
    obtain ⟨h8, h9⟩ := sl_found_lt H.found (by omega)
    refine sl_esc_branch X hX f ihS ihU S2 _ i1 _ _ hpc2 (sl_kv_k hK1' hK2 (by simp)) ?_ ?_ ?_ ?_ ?_ ?_
      hmem1 hq ?_ ?_ (by omega) (by simpa [List.append_assoc] using hres) hin.2
    · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact H.x11
    · rw [hK2.2.2.1 _ (by simp)]; exact h12'
    · rw [hK2.2.2.1 _ (by simp), h14']; simp [Nat.add_assoc]
    · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h8
    · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h9
    · rw [hK2.2.2.2, hv1]; simp [List.any_map]
    · simp; omega
    · rcases H.quote with h | h
      · exact h
      · omega

end SimdJson.Stage2
