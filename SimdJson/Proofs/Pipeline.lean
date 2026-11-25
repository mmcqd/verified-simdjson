import SimdJson.Proofs.PipelineLemmas

/-!
# The two kernels together: the proof

`pipeline_correct`: `PipelineStatement` follows from `Stage2CorrectStatement`. The caller's
memory after Stage 1 is rearranged into Stage 2's `ReadOnlyMemory ∗ WritableMemory` plus the
`Leftover`, which is framed through the Stage 2 call.
-/

namespace SimdJson.Pipeline

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Bridge (inputBytes inputBytes_length)
open SimdJson.Proofs.Stage1Loop (u64Buf extraMem)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)

/-- Three byte blocks at the front of the context become read-only. -/
theorem Satisfies.to_ro3 {m : Memory} {a b c : BitVec 64} {x y z : List (BitVec 8)}
    {T W L R : SepProp}
    (h : m ⊨ ((((a ↦ₛ x) ∗ ((b ↦ₛ y) ∗ ((c ↦ₛ z) ∗ T))) ∗ W) ∗ L) ∗ R) :
    m ⊨ ((((a ↦ᵣ x) ∗ ((b ↦ᵣ y) ∗ ((c ↦ᵣ z) ∗ T))) ∗ W) ∗ L) ∗ R := by
  have e1 : (((((a ↦ₛ x) ∗ ((b ↦ₛ y) ∗ ((c ↦ₛ z) ∗ T))) ∗ W) ∗ L) ∗ R) =
      ((a ↦ₛ x) ∗ ((b ↦ₛ y) ∗ ((c ↦ₛ z) ∗ (T ∗ (W ∗ (L ∗ R)))))) := by ac_rfl
  rw [e1] at h
  have h1 := Satisfies.pointsToBytes_to_ro h
  have h2 := Satisfies.to_ro_mid h1
  have e2 : ((a ↦ᵣ x) ∗ ((b ↦ᵣ y) ∗ ((c ↦ₛ z) ∗ (T ∗ (W ∗ (L ∗ R)))))) =
      (((a ↦ᵣ x) ∗ (b ↦ᵣ y)) ∗ ((c ↦ₛ z) ∗ (T ∗ (W ∗ (L ∗ R))))) := by ac_rfl
  rw [e2] at h2
  have h3 := Satisfies.to_ro_mid h2
  have e3 : ((((a ↦ᵣ x) ∗ ((b ↦ᵣ y) ∗ ((c ↦ᵣ z) ∗ T))) ∗ W) ∗ L) ∗ R =
      (((a ↦ᵣ x) ∗ (b ↦ᵣ y)) ∗ ((c ↦ᵣ z) ∗ (T ∗ (W ∗ (L ∗ R))))) := by ac_rfl
  rw [e3]
  exact h3

theorem pipeline_correct (h2 : SimdJson.Stage2.Stage2CorrectStatement) : PipelineStatement := by
  intro base c x entry outData bitmapData tapeData strData stackData hwf hutf8 hclosed hidx hbm
    hpad hinwrap hidxwrap htape hbcap hstr hstack c2 hentry
  have hnle : indexCount c ≤ c.input.size := Stage1.referenceIndices_size_le c.input
  have hslack := hwf.out_has_slack
  have hwf2 : Stage2.Call.WellFormed c2 :=
    ⟨hwf.size_lt_2GiB, hutf8, hclosed, hpad, hinwrap, hidxwrap, htape⟩
  have hH := h2 base c2 entry outData tapeData strData stackData hwf2 hentry hidx hstr hstack
  have hF := SepWP.frame_exists (F := Leftover c outData bitmapData) hH
  refine SepWP.weaken_pre_frame ?_ (SepWP.mono hF ?_)
  · intro R hm
    -- the pieces of Stage 1's memory, in Stage 2's shape
    have hO : u32Buf c.out c.outCap outData =
        u32Buf c.out (indexCount c + 8) outData ∗
        u32Buf (c.out + BitVec.ofNat 64 (4 * (indexCount c + 8))) (c.outCap - (indexCount c + 8))
          (fun i => outData (indexCount c + 8 + i)) := by
      have := u32Buf_split c.out (indexCount c + 8) (c.outCap - (indexCount c + 8)) outData
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact this
    have hB : u64Buf c.bitmap c.bitmapCap bitmapData =
        (c.bitmap ↦ₛ Stage2.u64Bytes (Stage1.blockCount c.input + 1)
          (fun b => if b < Stage1.blockCount c.input then bsBitmapWord c.input b
            else bitmapData (Stage1.blockCount c.input))) ∗
        u64Buf (c.bitmap + BitVec.ofNat 64 (8 * (Stage1.blockCount c.input + 1)))
          (c.bitmapCap - (Stage1.blockCount c.input + 1))
          (fun i => bitmapData (Stage1.blockCount c.input + 1 + i)) := by
      have := u64Buf_split c.bitmap (Stage1.blockCount c.input + 1)
        (c.bitmapCap - (Stage1.blockCount c.input + 1)) bitmapData
      rw [Nat.add_sub_cancel' hbcap] at this
      rw [this, u64Buf_eq_bytes']
      congr 2
      apply u64Bytes_congr
      intro b hb
      by_cases hlt : b < Stage1.blockCount c.input
      · rw [if_pos hlt, hbm b hlt]
      · rw [if_neg hlt, show b = Stage1.blockCount c.input by omega]
    have hE : extraMem c.extra c.bitmap (firstBsBlockOffset c.input) =
        (c.extra ↦ₛ Stage2.u64Bytes 2
          (fun i => if i = 0 then c.bitmap else firstBsBlockOffset c.input)) := by
      rw [← u64Buf_eq_bytes']
      simp only [u64Buf, extraMem, sepConj_emp]
      rfl
    have hA : (c.buf ↦ₛ (inputBytes c.input ++ x.padding)) =
        (c.buf ↦ₛ inputBytes c.input) ∗ ((c.buf + BitVec.ofNat 64 c.input.size) ↦ₛ x.padding) := by
      rw [pointsToBytes_append, inputBytes_length]
    have hmem : CallerMemory c x entry.sp outData bitmapData tapeData strData stackData =
        (((c.buf ↦ₛ (inputBytes c.input ++ x.padding)) ∗
          ((c.extra ↦ₛ Stage2.u64Bytes 2
            (fun i => if i = 0 then c.bitmap else firstBsBlockOffset c.input)) ∗
          ((c.bitmap ↦ₛ Stage2.u64Bytes (Stage1.blockCount c.input + 1)
            (fun b => if b < Stage1.blockCount c.input then bsBitmapWord c.input b
              else bitmapData (Stage1.blockCount c.input))) ∗
          (x.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec)))) ∗
         (u32Buf c.out (indexCount c + 8) outData ∗ u64Buf x.tape x.tapeCap tapeData ∗
          (x.strbuf ↦ₛ strData) ∗ ((entry.sp - BitVec.ofNat 64 Stage2.stackBytes) ↦ₛ stackData))) ∗
        Leftover c outData bitmapData := by
      unfold CallerMemory Stage1.CallerMemory Leftover SimdJson.Proofs.TailCopyAsm.bytesAt
      rw [hO, hB, hE, hA]
      ac_rfl
    rw [hmem] at hm
    exact Satisfies.to_ro3 hm
  · rintro final memory _ _ ⟨P₀, hent, idxData', tapeData', strData', stackData', hent0, hlen,
      hslen, hcorrect, hidx', hregs⟩
    refine ⟨idxData', tapeData', strData', stackData', ?_, hlen, hslen, hcorrect, hidx', hregs⟩
    rw [← sepConj_assoc]
    exact Entails.trans hent (sepConj_mono_left hent0)

end SimdJson.Pipeline
