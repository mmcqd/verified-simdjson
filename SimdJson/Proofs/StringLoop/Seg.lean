import SimdJson.Proofs.StringLoop.Copy

/-!
# The escape loop: one segment copy of `.Lu_seg`, `0x1a14 → 0x1a70`

From the cursor `i`, copy the bytes up to `e = min x8 q` (none if `e ≤ i`) and fold them into `v25`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- Sublist side conditions `∀ r, r ∈ l₁ → r ∈ l₂` for concrete register lists. -/
macro "sl_sub" : tactic => `(tactic| simp [List.forall_mem_cons])

theorem sl_ctrl_any (ib : List (BitVec 8)) (a len : Nat) (L : Prop) (j' r : Nat) (hr : r = len - 32 * j')
    (hj : 32 * j' < len) :
    ((L ∨ CtrlIn ib a len (fun t => t < 32 * j')) ∨
      ∃ u, u < r ∧ (ib.getD (a + 32 * j' + u) 0#8).toNat < 0x20) ↔
    L ∨ ∃ t, t < len ∧ (ib.getD (a + t) 0#8).toNat < 0x20 := by
  unfold CtrlIn
  constructor
  · rintro ((h | ⟨t, h1, _, h3⟩) | ⟨u, hu, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, h1, h3⟩
    · exact Or.inr ⟨32 * j' + u, by omega, by rw [← Nat.add_assoc]; exact h⟩
  · rintro (h | ⟨t, h1, h3⟩)
    · exact Or.inl (Or.inl h)
    · by_cases ht : t < 32 * j'
      · exact Or.inl (Or.inr ⟨t, h1, ht, h3⟩)
      · exact Or.inr ⟨t - 32 * j', by omega, by rw [show a + 32 * j' + (t - 32 * j') = a + t by omega]; exact h3⟩

theorem sl_data_eta (D : Data) : ({ D with str := D.str } : Data) = D := by cases D; rfl

/-- **A segment copy** (`0x1a14` to `0x1a70`): with `e = min B q`, copies `[i, e)` to `dst` (the
    string buffer then holds `blit … L'` for some `L' ≥ e - i`, or nothing if `e ≤ i`) and folds the
    bytes into `v25`. -/
theorem sl_seg (base : BitVec 64) (c : Call) (entry : State) (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (D : Data) (S : State) (B q i dst : Nat)
    (hpc : S.pc = base + 0x1a14#64) (hrun : S.status = .Running) (hsp : S.sp = entry.sp - 432#64)
    (h0 : S.readReg64 .x0 = c.buf) (h8 : S.readReg64 .x8 = BitVec.ofNat 64 B)
    (h11 : S.readReg64 .x11 = c.buf + BitVec.ofNat 64 q)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (hB : B ≤ c.input.size + 127) (hq : q < c.input.size) (hi : i ≤ q)
    (hroom : dst + (min B q - i) + 32 ≤ D.str.length)
    (hk : ∀ (S' : State) (L' : Nat), S'.pc = base + 0x1a70#64 →
      KeepsV [.x2, .x3, .x10, .x12, .x13, .x14, .x15] [0#5, 1#5, 2#5, 3#5, 25#5] S S' →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (if i < min B q then min B q else i) →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + (min B q - i)) →
      (Low (S'.readVReg128 25#5) ↔ Low (S.readVReg128 25#5) ∨
        ∃ t, t < min B q - i ∧ ((inBuf c).getD (i + t) 0#8).toNat < 0x20) →
      min B q - i ≤ L' → L' ≤ min B q - i + 32 →
      Run base c entry r S' (LiveMemory base c entry { D with str := blit D.str (inBuf c) dst i L' })) :
    Run base c entry r S (LiveMemory base c entry D) := by
  have hib := inBuf_length c hwf
  refine sl_seg_head base c S B q i dst hpc hrun hwf h0 h8 h11 h12 h14 hB hq hi ?_ ?_
  · intro hc S' hpc' hK'
    have := hk S' 0 hpc' (sl_kv_of_k (sl_keeps_mono hK' (by sl_sub))) ?_ ?_ ?_ (by omega) (by omega)
    · rw [blit_zero] at this; exact this
    · rw [hK'.2.2.1 _ (by simp), h12, if_neg (by omega)]
    · rw [hK'.2.2.1 _ (by simp), h14, show min B q - i = 0 by omega, Nat.add_zero]
    · rw [hK'.2.2.2]
      constructor
      · exact Or.inl
      · rintro (h | ⟨t, ht, _⟩)
        · exact h
        · omega
  · intro hc S1 hpc1 hK1 h2 h3 h12' h14' h10
    have hK1v : KeepsV [.x2, .x3, .x10, .x12, .x14, .x15] [0#5, 1#5, 2#5, 3#5, 25#5] S S1 :=
      sl_kv_of_k hK1
    have hlen : min B q ≤ q := Nat.min_le_right _ _
    have := sl_copy_loop base c entry r hwf i (min B q - i) dst D S1 (Low (S.readVReg128 25#5))
      (by omega) (by omega) ?_ (min B q - i) 0 S1 (by omega) hpc1 (sl_kv_refl hK1.1) (by omega)
      (by rw [h2]; simp) (by rw [h3]; simp) (by rw [h10]; simp) ?_
    · simp only [Nat.mul_zero, blit_zero] at this; exact this
    · intro j' st hpc' hKs hj1 hj2 h10' hv0 hv1 hlow'
      have hsp' : st.sp = entry.sp - 432#64 := by rw [hKs.2.1, hK1.2.1, hsp]
      refine sl_copy_tail base c entry _ st (inBuf c) (i + 32 * j') (min B q - i - 32 * j') hpc' hKs.1
        hsp' (by omega) h10' hv0 (by rw [hv1]) ?_
      intro S' hpc'' hK'' hlow''
      have hK3 := sl_kv_comp (ws := [.x2, .x3, .x10, .x12, .x13, .x14, .x15])
        (vs := [0#5, 1#5, 2#5, 3#5, 25#5]) hK1v hKs (by sl_sub) (by sl_sub) (by sl_sub) (by sl_sub)
      refine hk S' (32 * j' + 32) hpc''
        (sl_kv_comp hK3 hK'' (by sl_sub) (by sl_sub) (by sl_sub) (by sl_sub)) ?_ ?_ ?_ (by omega) (by omega)
      · rw [hK''.2.2.1 _ (by simp), hKs.2.2.1 _ (by simp), h12', if_pos hc]
      · rw [hK''.2.2.1 _ (by simp), hKs.2.2.1 _ (by simp), h14']
      · rw [hlow'', hlow']
        exact sl_ctrl_any (inBuf c) i (min B q - i) _ j' _ rfl hj1
    · rw [hK1.2.2.2]
      unfold CtrlIn
      constructor
      · exact Or.inl
      · rintro (h | ⟨t, _, ht, _⟩)
        · exact h
        · omega

end SimdJson.Stage2
