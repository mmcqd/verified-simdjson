import SimdJson.Proofs.NumMant.ChunkE
import SimdJson.Proofs.NumMant.MantPure

/-!
# Number mantissa: the entry and the short integer path at the array site (`.La_num`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

/-- Fetch at `base + k` from a decode equation, `k` a literal. -/
theorem nm_fetch (base : BitVec 64) {off : Nat} {inst : Instr}
    (h : stage2Tree.fetchDecodeAt off = some inst) {k : BitVec 64}
    (hk : k = BitVec.ofNat 64 off := by decide) (hoff : off < 2 ^ 64 := by decide) :
    (machineCode base).fetch (base + k) = some inst := by
  subst hk; exact stage2_fetch base h hoff

theorem nk_not {r : Reg} (hr : r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15]) :
    r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  simpa using hr

theorem digStart_le (rd : Nat → UInt8) (p : Nat) : digStart rd p ≤ p + 1 := by
  unfold digStart; split <;> omega

/-- **The entry and the short integer path of `NUMBER` at `.La_num`.** From the handler's
    entry the code reaches one of four points, changing only `x10 … x15`, the flags and
    `v0 … v7`: `.Lfail` (the mantissa phase fails), label `91:` (16 digits), label `4:` (a point
    after `1 … 15` digits: the fraction paths' entry) or label `50:` (`fastMant = .int v q`). -/
theorem num_entry_arr {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (p : Nat)
    (hwf : c.WellFormed) (hp : p < c.input.size)
    (hpc : s.pc = base + Stage2Labels.a_num) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = c.buf) (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx10 : s.readReg64 .x10 = (byte (inputOf c.input) p).toBitVec.zeroExtend 64)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hv18 : s.readVReg128 18#5 = tableVec 13136) (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hlong : ∀ s' : State, s'.pc = base + 0x628#64 → NumKeeps s s' →
      digitRun (numRd c) (digStart (numRd c) p) 16 = 16 →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (digStart (numRd c) p) →
      s'.readReg64 .x11 = negBit (numRd c) p →
      s'.readReg64 .x10 = (numRd c (digStart (numRd c) p)).toBitVec.zeroExtend 64 →
      s'.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) (digStart (numRd c) p)) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ s' : State, s'.pc = base + 0x3d0#64 → NumKeeps s s' →
      1 ≤ digitRun (numRd c) (digStart (numRd c) p) 16 →
      digitRun (numRd c) (digStart (numRd c) p) 16 < 16 →
      (numRd c (digStart (numRd c) p) = 0x30 → digitRun (numRd c) (digStart (numRd c) p) 16 = 1) →
      numRd c (digStart (numRd c) p + digitRun (numRd c) (digStart (numRd c) p) 16) = 0x2e →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (digStart (numRd c) p) →
      s'.readReg64 .x11 = negBit (numRd c) p →
      s'.readReg64 .x14 = BitVec.ofNat 64 (digitRun (numRd c) (digStart (numRd c) p) 16) →
      s'.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) (digStart (numRd c) p)) →
      s'.readReg64 .x10 = (numRd c (digStart (numRd c) p)).toBitVec.zeroExtend 64 →
      s'.readReg64 .x15 = (0x2e : UInt8).toBitVec.zeroExtend 64 →
      s'.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) (digStart (numRd c) p)) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hint : ∀ (s' : State) (v q : Nat), s'.pc = base + 0x368#64 → NumKeeps s s' →
      fastMant (numRd c) p = .int v q →
      s'.readReg64 .x14 = BitVec.ofNat 64 v →
      s'.readReg64 .x11 = negBit (numRd c) p →
      s'.readReg64 .x13 = (numRd c q).toBitVec.zeroExtend 64 →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hD := digStart_le (numRd c) p
  have hx10' : s.readReg64 .x10 = (numRd c p).toBitVec.zeroExtend 64 := by
    rw [hx10, numRd_lt c hp]
  refine chunkA base 0x2d8#64 s (numRd c) c.buf p hpc hrun (nm_fetch base nm_decode_0x2d8) (nm_fetch base nm_decode_0x2dc) (nm_fetch base nm_decode_0x2e0) (nm_fetch base nm_decode_0x2e4) hx0 hx9 hx10' ?_
  intro s1 h1pc h1run h1sp h1x11 h1x12 h1r h1v
  refine chunkB base 0x2e8#64 c entry d s1 _ hwf (by omega) h1pc h1run (nm_fetch base nm_decode_0x2e8) (nm_fetch base nm_decode_0x2ec) (nm_fetch base nm_decode_0x2f0) (nm_fetch base nm_decode_0x2f4) (nm_fetch base nm_decode_0x2f8) (nm_fetch base nm_decode_0x2fc) h1x12
    (by rw [h1v, hv16]) (by rw [h1v, hv17]) ?_
  intro s2 h2pc h2run h2sp h2x13 h2x10 h2v2 h2r h2v
  refine chunkC base 0x300#64 808#64 5832#64 5816#64 168#64 (base + 0x628#64)
    (base + Stage2Labels.fail) (base + 0x3d0#64) c entry d s2 _ hwf (by omega) h2pc h2run (nm_fetch base nm_decode_0x300) (nm_fetch base nm_decode_0x304) (nm_fetch base nm_decode_0x308) (nm_fetch base nm_decode_0x30c) (nm_fetch base nm_decode_0x310) (nm_fetch base nm_decode_0x314) (nm_fetch base nm_decode_0x318) (nm_fetch base nm_decode_0x31c) (nm_fetch base nm_decode_0x320) (nm_fetch base nm_decode_0x324) (nm_fetch base nm_decode_0x328)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    h2x10 (by rw [h2r _ (by simp), h1x12]) h2x13 ?_ ?_ ?_
  · intro s3 h3pc h3run h3sp h16 h3r h3v
    refine hlong s3 h3pc ⟨h3run, by rw [h3sp, h2sp, h1sp], ?_, ?_⟩ h16
      (by rw [h3r, h2r _ (by simp), h1x12]) (by rw [h3r, h2r _ (by simp), h1x11])
      (by rw [h3r, h2x10]) (by rw [h3v, h2v2])
    · intro r hr
      have h := nk_not hr
      rw [h3r, h2r _ (by simp [h.1, h.2.2.2.1]), h1r _ (by simp [h.2.1, h.2.2.1])]
    · intro i hi
      rw [h3v, h2v _ hi, h1v]
  · intro s3 h3pc h3run h3sp hlt hfl h3r h3v
    refine hfail s3 h3pc ⟨h3run, by rw [h3sp, h2sp, h1sp], ?_, ?_⟩ (mant_fail _ _ hlt hfl)
    · intro r hr
      have h := nk_not hr
      rw [h3r _ (by simp [h.2.2.2.2.1, h.2.2.2.2.2]), h2r _ (by simp [h.1, h.2.2.2.1]),
        h1r _ (by simp [h.2.1, h.2.2.1])]
    · intro i hi
      rw [h3v, h2v _ hi, h1v]
  · intro s3 b h3pc h3run h3sp hK1 hK hz hb h3x14 h3x15 h3r h3v
    have hx12' : s3.readReg64 .x12 = c.buf + BitVec.ofNat 64 (digStart (numRd c) p) := by
      rw [h3r _ (by simp), h2r _ (by simp), h1x12]
    have hx11' : s3.readReg64 .x11 = negBit (numRd c) p := by
      rw [h3r _ (by simp), h2r _ (by simp), h1x11]
    have hkeep : ∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15] →
        s3.readReg64 r = s.readReg64 r := by
      intro r hr
      have h := nk_not hr
      rw [h3r _ (by simp [h.2.2.2.2.1, h.2.2.2.2.2]), h2r _ (by simp [h.1, h.2.2.2.1]),
        h1r _ (by simp [h.2.1, h.2.2.1])]
    have hvk : ∀ i : BitVec 5, 8 ≤ i.toNat → s3.readVReg128 i = s.readVReg128 i := by
      intro i hi; rw [h3v, h2v _ hi, h1v]
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h3pc
      have hd : numRd c (digStart (numRd c) p + digitRun (numRd c) (digStart (numRd c) p) 16) ≠
          0x2e := fun e => by simpa using hb.mpr e
      refine chunkE base 0x32c#64 s3 (numRd c) c.buf _ _ (by rw [h3pc]; rfl) h3run (nm_fetch base nm_decode_0x32c) (nm_fetch base nm_decode_0x330) (nm_fetch base nm_decode_0x334) (nm_fetch base nm_decode_0x338) (nm_fetch base nm_decode_0x33c) (nm_fetch base nm_decode_0x340) (nm_fetch base nm_decode_0x344) (nm_fetch base nm_decode_0x348) (nm_fetch base nm_decode_0x34c) (nm_fetch base nm_decode_0x350) (nm_fetch base nm_decode_0x354) (nm_fetch base nm_decode_0x358) (nm_fetch base nm_decode_0x35c) (nm_fetch base nm_decode_0x360) (nm_fetch base nm_decode_0x364)
        hK1 (by omega) (fun j hj => digitRun_digit _ _ _ j hj) h3x14 h3x15 hx12'
        (by rw [hkeep _ (by simp)]; exact hx21) (by rw [h3v, h2v2])
        (by rw [hvk _ (by decide)]; exact hv18) (by rw [hvk _ (by decide)]; exact hv21)
        (by rw [hvk _ (by decide)]; exact hv22) (by rw [hvk _ (by decide)]; exact hv23) ?_
      intro s4 h4pc h4run h4sp h4x14 h4x13 h4x12 h4r h4v
      refine hint s4 _ _ (by rw [h4pc]; rfl) ⟨h4run, by rw [h4sp, h3sp, h2sp, h1sp], ?_, ?_⟩
        (mant_int _ _ hK1 hK hz hd) h4x14 (by rw [h4r _ (by simp), hx11']) h4x13 h4x12
      · intro r hr
        rw [h4r _ (by have h := nk_not hr; simp [h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          h.2.2.2.2.2]), hkeep _ hr]
      · intro i hi
        rw [h4v _ hi, hvk _ hi]
    · simp only [ite_true] at h3pc
      have hdot := hb.mp rfl
      refine hfrac s3 h3pc ⟨h3run, by rw [h3sp, h2sp, h1sp], hkeep, hvk⟩ hK1 hK hz hdot hx12'
        hx11' h3x14 (by rw [h3r _ (by simp), h2x13]) (by rw [h3r _ (by simp), h2x10])
        (by rw [h3x15, hdot]) (by rw [h3v, h2v2])

end SimdJson.Stage2.NumMant
