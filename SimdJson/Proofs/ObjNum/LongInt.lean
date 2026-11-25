import SimdJson.Proofs.ObjNum.Gen

/-!
# Numbers in objects: the long integer path (label `91:`), keeping `x11`

A copy of `NumMant.num_long_obj` (`NumMant/LongObj.lean`, same proof) whose exits also say that
`x11` (the sign) is unchanged: the frozen statement's `NumKeeps` leaves `x10 … x15` open, and
the tails after it (and `.Lnum_generic`) need `x11`.
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

/-- **The long integer path at `.Lo_num` (label `91:`, 16 leading digits).** `.Lfail` after a
    leading `0`; label `9:` (the `bl .Lnum_generic0` site) when `fastMant = .generic`; else
    label `50:` with `fastMant = .int v q`. -/
theorem on_num_long_obj {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (p : Nat)
    (hwf : c.WellFormed) (hp : p < c.input.size)
    (hpc : s.pc = base + 0x1228#64) (hrun : s.status = .Running)
    (h16 : digitRun (numRd c) (digStart (numRd c) p) 16 = 16)
    (hx10 : s.readReg64 .x10 = (numRd c (digStart (numRd c) p)).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 (digStart (numRd c) p))
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hx22 : s.readReg64 .x22 = 10000000000000000#64)
    (hx23 : s.readReg64 .x23 = 0x00000001000a0064#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) (digStart (numRd c) p)))
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hgen : ∀ s' : State, s'.pc = base + 0x14e4#64 → NumKeeps s s' →
      s'.readReg64 .x11 = s.readReg64 .x11 → fastMant (numRd c) p = .generic →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hint : ∀ (s' : State) (v q : Nat), s'.pc = base + 0xddc#64 → NumKeeps s s' →
      s'.readReg64 .x11 = s.readReg64 .x11 → fastMant (numRd c) p = .int v q →
      s'.readReg64 .x14 = BitVec.ofNat 64 v →
      s'.readReg64 .x13 = (numRd c q).toBitVec.zeroExtend 64 →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hD := digStart_le (numRd c) p
  generalize hDd : digStart (numRd c) p = D at *
  refine chunkL1 base 0x1228#64 _ (base + Stage2Labels.fail) c entry d s D hwf (by omega) hpc hrun
    (nm_fetch base nm_decode_0x1228) (nm_fetch base nm_decode_0x122c) (nm_fetch base nm_decode_0x1230) (nm_fetch base nm_decode_0x1234) (nm_fetch base nm_decode_0x1238) (nm_fetch base nm_decode_0x123c) (nm_fetch base nm_decode_0x1240) (by rw [BitVec.add_assoc]; rfl) hx10 hx12 hv16 hv17 ?_ ?_
  · intro s1 h1pc h1run h1sp h0 h1r h1v
    refine hfail s1 h1pc ⟨h1run, h1sp, fun r _ => h1r r, fun i _ => h1v i⟩ ?_
    rw [← hDd] at h16 h0; exact mantL_fail _ _ h16 h0
  intro s1 h1pc h1run h1sp h0 h1x13 h1v3 h1r h1v2 h1v
  refine chunkL2 base 0x1244#64 _ _ _ (base + 0x14e4#64) c entry d s1 D hwf (by omega) h1pc h1run
    (nm_fetch base nm_decode_0x1244) (nm_fetch base nm_decode_0x1248) (nm_fetch base nm_decode_0x124c) (nm_fetch base nm_decode_0x1250) (nm_fetch base nm_decode_0x1254) (nm_fetch base nm_decode_0x1258) (nm_fetch base nm_decode_0x125c) (nm_fetch base nm_decode_0x1260) (nm_fetch base nm_decode_0x1264) (nm_fetch base nm_decode_0x1268) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) h1x13 (by rw [h1r _ (by simp), hx12]) ?_ ?_
  · intro s2 h2pc h2run h2sp hg h2r h2v
    refine hgen s2 h2pc ⟨h2run, by rw [h2sp, h1sp], ?_, ?_⟩
      (by rw [h2r _ (by simp), h1r _ (by simp)]) ?_
    · intro r hr
      have h := nk_not hr
      rw [h2r _ (by simp [h.2.2.2.1, h.2.2.2.2.1]), h1r _ (by simp [h.2.2.2.1])]
    · intro i hi; rw [h2v, h1v _ hi]
    · rw [← hDd] at h16 h0 hg; exact mantL_generic _ _ h16 h0 hg
  intro s2 h2pc h2run h2sp hil2 hdot h2x14 h2x13 h2r h2v
  generalize hI : digitRun (numRd c) (D + 16) 16 = il2 at hil2 hdot h2x14 h2x13
  have hv2' : s2.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D) := by
    rw [h2v, h1v2, hv2]
  have hv3' : s2.readVReg128 3#5 = BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)) := by
    rw [h2v, h1v3]
  have hdig : ∀ j, j < 16 + il2 → isDigit (numRd c (D + j)) = true := by
    intro j hj
    by_cases hj16 : j < 16
    · exact digitRun_digit _ _ _ j (by rw [h16]; exact hj16)
    · have := digitRun_digit (numRd c) (D + 16) 16 (j - 16) (by rw [hI]; omega)
      rwa [show D + 16 + (j - 16) = D + j by omega] at this
  refine chunkL3 base 0x126c#64 s2 _ _ il2 hil2 h2pc h2run (nm_fetch base nm_decode_0x126c) (nm_fetch base nm_decode_0x1270) (nm_fetch base nm_decode_0x1274) (nm_fetch base nm_decode_0x1278) (nm_fetch base nm_decode_0x127c) (nm_fetch base nm_decode_0x1280) h2x14 hv2' hv3'
    (by rw [h2v, h1v _ (by decide), hv19]) (by rw [h2v, h1v _ (by decide), hv20]) ?_
  intro s3 X h3pc h3run h3sp hX8 h3v4 h3v5 h3r h3v
  refine chunkE2 base 0x1284#64 s3 _ h3pc h3run (nm_fetch base nm_decode_0x1284) (nm_fetch base nm_decode_0x1288) (nm_fetch base nm_decode_0x128c) (nm_fetch base nm_decode_0x1290) (nm_fetch base nm_decode_0x1294) (nm_fetch base nm_decode_0x1298) h3v4
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide), hv21])
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide), hv22])
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide), hv23]) ?_
  intro s4 h4pc h4run h4sp h4v4 h4r h4v
  have hlo := long_conv_lo (numRd c) D il2 hil2 hdig X hX8 (vecPair (BitVec.ofNat 128 (digitLanes (numRd c) D))
      (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)))) (by simp [vecPair])
    (by simp [vecPair])
  have hhi := hi_val _ _ (long_conv_hi (numRd c) D il2 hil2 (fun j hj => hdig j (by omega)) X hX8
    (vecPair (BitVec.ofNat 128 (digitLanes (numRd c) D))
      (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)))) (by simp [vecPair]) (by simp [vecPair]))
  refine chunkL5 base 0x129c#64 _ (base + 0xddc#64) s4 _ _ c.buf D (16 + il2) _ _ h4pc h4run
    (nm_fetch base nm_decode_0x129c) (nm_fetch base nm_decode_0x12a0) (nm_fetch base nm_decode_0x12a4) (nm_fetch base nm_decode_0x12a8) (nm_fetch base nm_decode_0x12ac) (nm_fetch base nm_decode_0x12b0) (nm_fetch base nm_decode_0x12b4) (nm_fetch base nm_decode_0x12b8) (nm_fetch base nm_decode_0x12bc) (by rw [BitVec.add_assoc]; rfl)
    (by rw [h4r, h3r _ (by simp), h2x14])
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp), hx12])
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp), hx21]) _ _
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp), hx22])
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp), hx23]) rfl rfl h4v4
    (by rw [h4v _ (by decide), h3v5]) hlo hhi ?_
  intro s5 h5pc h5run h5sp h5x14 h5x12 h5r h5v
  have hm := mantL_int (numRd c) p (by rw [hDd]; exact h16) (by rw [hDd]; exact h0)
    (by rw [hDd, hI]; exact hil2) (by rw [hDd, hI]; exact hdot)
  rw [hDd, hI] at hm
  have hv : decVal (numRd c) D il2 * 10000000000000000 + decVal (numRd c) (D + il2) 16 =
      decVal (numRd c) D (16 + il2) := by
    rw [Nat.add_comm 16 il2, decVal_add]
  refine hint s5 _ _ h5pc ⟨h5run, by rw [h5sp, h4sp, h3sp, h2sp, h1sp], ?_, ?_⟩
    (by rw [h5r _ (by simp), h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)]) hm
    (by rw [h5x14, hv]) (by rw [h5r _ (by simp), h4r, h3r _ (by simp), h2x13])
    (by rw [h5x12, Nat.add_assoc])
  · intro r hr
    have h := nk_not hr
    rw [h5r _ (by simp [h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]), h4r,
      h3r _ (by simp [h.2.2.2.2.2]), h2r _ (by simp [h.2.2.2.1, h.2.2.2.2.1]),
      h1r _ (by simp [h.2.2.2.1])]
  · intro i hi
    rw [h5v, h4v _ (by intro e; subst e; simp at hi), h3v _ hi, h2v, h1v _ hi]

end SimdJson.Stage2.NumMant
