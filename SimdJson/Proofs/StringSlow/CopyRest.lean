import SimdJson.Proofs.StringSlow.CopyLong

/-!
# `.Lstring_copy_long` from `0x1d1c` to `ret`

The last-32-bytes read (`long_head`), the block loop (`copy_loop`), the last block (`long_tail`),
over an abstract state.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem low_last32 (ib : List (BitVec 8)) (a len : Nat) (hlen : 32 ≤ len) :
    Low (umin16 (vec16 ib (a + len - 32)) (vec16 ib (a + len - 32 + 16))) ↔
      CtrlIn ib a len (fun t => t < 32 * 0 ∨ len - 32 ≤ t) := by
  rw [low_umin16, low_vec16, low_vec16]
  unfold CtrlIn
  constructor
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    · exact ⟨len - 32 + u, by omega, by omega, by
        rw [show a + (len - 32 + u) = a + len - 32 + u by omega]; exact h⟩
    · exact ⟨len - 16 + u, by omega, by omega, by
        rw [show a + (len - 16 + u) = a + len - 32 + 16 + u by omega]; exact h⟩
  · rintro ⟨t, h1, h2, h3⟩
    by_cases ht : t < len - 16
    · exact Or.inl ⟨t - (len - 32), by omega, by
        rw [show a + len - 32 + (t - (len - 32)) = a + t by omega]; exact h3⟩
    · exact Or.inr ⟨t - (len - 16), by omega, by
        rw [show a + len - 32 + 16 + (t - (len - 16)) = a + t by omega]; exact h3⟩

theorem data_str_eta (D : Data) : ({ D with str := D.str } : Data) = D := rfl

theorem copy_long_rest (base : BitVec 64) (c : Call) (entry : State)
    (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed) (D1 : Data) (S1 : State)
    (a len dst : Nat)
    (hpc : S1.pc = base + 0x1d1c#64) (hrun : S1.status = .Running)
    (h13 : S1.readReg64 .x13 = c.buf + BitVec.ofNat 64 a)
    (h14 : S1.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (h5 : S1.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 (dst + len))
    (h10 : S1.readReg64 .x10 = c.buf + BitVec.ofNat 64 (a + len))
    (h12 : S1.readReg64 .x12 = BitVec.ofNat 64 len)
    (hlen : 32 < len) (hin : a + len + 32 ≤ (inBuf c).length)
    (hroom : dst + len + 32 ≤ D1.str.length)
    (hfin : ∀ (S' : State) (j' : Nat), S'.pc = S1.readReg64 .x30 →
      KeepsV [.x5, .x13, .x14, .x15] [0#5, 1#5, 2#5, 3#5, 25#5] S1 S' →
      32 * j' < len → len ≤ 32 * j' + 32 →
      S'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 (dst + len) + 1#64 →
      (Low (S'.readVReg128 25#5) ↔ Low (S1.readVReg128 25#5) ∨
        CtrlIn (inBuf c) a len (fun t => t < 32 * j' ∨ len - 32 ≤ t)) →
      Run base c entry r S' (LiveMemory base c entry
        { D1 with str := ByteSlice.write8 (blit D1.str (inBuf c) dst a (32 * j' + 32)) (dst + len) 0#8 })) :
    Run base c entry r S1 (LiveMemory base c entry D1) := by
  unfold Run
  refine long_head base c entry D1 S1 (a + len - 32) (BitVec.ofNat 64 len) hpc hrun
    (by rw [h10, show a + len - 32 + 32 = a + len by omega]) h12 (by omega) ?_
  intro S2 hpc2 hk2 h15 hv2
  have hsz := hwf.size_lt_2GiB
  have hib := inBuf_length c hwf
  have hloop := copy_loop base c entry r hwf a len dst D1 S2 (by omega) (by omega) ?_ len 0 S2
    (by omega) hpc2 (KeepsV.rfl' hk2.1) (by omega)
    (by rw [hk2.2.2.1 _ (by simp), h13]; simp)
    (by rw [hk2.2.2.1 _ (by simp), h14]; simp)
    (by rw [h15]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)
    (by rw [hv2]; exact low_last32 _ a len (by omega))
  · simp only [Nat.mul_zero, blit_zero] at hloop
    exact hloop
  · intro j' st hpcst hkst hj1 hj2 hst13 hst14 hlow
    refine long_tail base c entry _ st (a + 32 * j') (dst + 32 * j') (dst + len) hpcst hkst.1 hst13
      hst14 ?_ (by omega) (by simp [blit_length]; omega) (by simp [blit_length]; omega) ?_
    · rw [hkst.2.2.1 _ (by simp), hk2.2.2.1 _ (by simp), h5]
    · intro S' hpc' hk' h5' hv25
      have hx30 : st.readReg64 .x30 = S1.readReg64 .x30 := by
        rw [hkst.2.2.1 _ (by simp), hk2.2.2.1 _ (by simp)]
      have hkk : KeepsV [.x5, .x13, .x14, .x15] [0#5, 1#5, 2#5, 3#5, 25#5] S1 S' :=
        KeepsV.trans (KeepsV.trans (hk2.mono (by simp) (by simp))
          (hkst.mono (by simp) (by simp))) (hk'.mono (by simp) (by simp))
      have hm : ({ ({ D1 with str := blit D1.str (inBuf c) dst a (32 * j') } : Data) with
          str := tailStr c (blit D1.str (inBuf c) dst a (32 * j')) (a + 32 * j') (dst + 32 * j')
            (dst + len) } : Data) =
          { D1 with str := ByteSlice.write8 (blit D1.str (inBuf c) dst a (32 * j' + 32)) (dst + len) 0#8 } := by
        simp only [tailStr]
        rw [write32B_blit _ _ _ _ _ (by omega)]
      have := hfin S' j' (hpc'.trans hx30) hkk hj1 hj2 h5' ?_
      · rw [← hm] at this; exact this
      · rw [hv25, low_umin16, hlow, hkst.2.2.2 _ (by simp), hk2.2.2.2 _ (by simp)]

end SimdJson.Stage2
