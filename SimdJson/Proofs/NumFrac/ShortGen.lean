import SimdJson.Proofs.NumFrac.ChunkS1
import SimdJson.Proofs.NumFrac.ChunkS2
import SimdJson.Proofs.NumFrac.ChunkS4
import SimdJson.Proofs.NumFrac.MantFrac

/-!
# Number mantissa: the short fraction path (label `4:`), generic in the site offset
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask fastMant Mant)
open SimdJson.Format.Stage2Tables (pow10Double)

set_option linter.literalFetch false

/-- A fetch at `base + ((k + a) + b)` from one at `base + (k + c)`, `a + b = c`. -/
theorem nf_fetch_shift {base k a b c : BitVec 64} {inst : Instr} (h : a + b = c)
    (hf : (machineCode base).fetch (base + (k + c)) = some inst) :
    (machineCode base).fetch (base + ((k + a) + b)) = some inst := by
  rw [BitVec.add_assoc, h]; exact hf

macro "nf_f " h:term : term => `(nf_fetch_shift rfl $h)

theorem nf_short_gen {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k o41 ofl t41 tfail : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 13#5) 4 63))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 14#5) 62 61))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.dataProc2 .W64 .LSRV (.gpr 15#5) (.gpr 15#5) (.gpr 13#5)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.cbz .W64 false (.gpr 15#5) o41))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.dataProc1 .W64 .RBIT (.gpr 15#5) (.gpr 15#5)))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 15#5) (.gpr 15#5)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 15#5) 2 63))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.cbz .W64 false (.gpr 13#5) ofl))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 7#5) 1024#12 false))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldrSimd .D64 1#5 (.RegOffset (.gpr 15#5) (.gpr 13#5) .UXTX 3)))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubShift .W32 .ADD (.gpr 15#5) (.gpr 14#5) (.gpr 13#5) .LSL 0))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 15#5) 16#12 false))
    (hf12 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 1#12 false))
    (hf13 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.simdInsDup true false 1#5 1#4 10#5 6#5))
    (hf14 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.simdInsDup true false 1#5 1#4 14#5 7#5))
    (hf15 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 18#5 4#5))
    (hf16 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.simdThreeSame true false 0#2 7#5 7#5 4#5 0#5))
    (hf17 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.simdThreeSame true true 0#2 0#5 16#5 4#5 4#5))
    (hf18 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.simdTbl true 4#5 0#2 false 2#5 4#5))
    (hf19 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.simdThreeSame true false 0#2 21#5 19#5 4#5 4#5))
    (hf20 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.simdTwoRegMisc true true 0#2 2#5 4#5 4#5))
    (hf21 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.simdThreeSame true false 1#2 22#5 19#5 4#5 4#5))
    (hf22 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.simdTwoRegMisc true true 1#2 2#5 4#5 4#5))
    (hf23 : (machineCode base).fetch (base + (k + 92#64)) =
      some (.simdThreeSame true false 2#2 23#5 19#5 4#5 4#5))
    (hf24 : (machineCode base).fetch (base + (k + 96#64)) =
      some (.simdThreeSame true false 2#2 4#5 23#5 4#5 4#5))
    (hf25 : (machineCode base).fetch (base + (k + 100#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 15#5) .LSL 0))
    (hf26 : (machineCode base).fetch (base + (k + 104#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf27 : (machineCode base).fetch (base + (k + 108#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 14#5) 32 63))
    (hf28 : (machineCode base).fetch (base + (k + 112#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 15#5)))
    (hf29 : (machineCode base).fetch (base + (k + 116#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 12#5) 0#64)))
    (ht41 : base + (k + 12#64) + o41 = t41) (htf : base + (k + 28#64) + ofl = tfail)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hx7 : s.readReg64 .x7 = c.tables)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) D))
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv18 : s.readVReg128 18#5 = tableVec 13136) (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (h41 : ∀ s' : State, s'.pc = t41 → NumKeeps s s' →
      digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il →
      s'.readReg64 .x12 = s.readReg64 .x12 → s'.readReg64 .x11 = s.readReg64 .x11 →
      s'.readReg64 .x14 = s.readReg64 .x14 → s'.readReg64 .x10 = s.readReg64 .x10 →
      s'.readVReg128 2#5 = s.readVReg128 2#5 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = tfail → NumKeeps s s' → fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig fl q : Nat), s'.pc = base + (k + 120#64) → NumKeeps s s' →
      fastMant (numRd c) p = .frac false sig fl q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofNat 64 fl →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      s'.readVReg128 1#5 = (BitVec.ofNat 64 (pow10Double fl)).zeroExtend 128 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hDp := digStart_le (numRd c) p
  rw [hD] at hDp
  have hm1 : 1 ≤ digitRun (numRd c) (digStart (numRd c) p) 16 := by rw [hD, hil]; exact h1
  have hm2 : digitRun (numRd c) (digStart (numRd c) p) 16 < 16 := by rw [hD, hil]; exact hlt
  have hm3 : numRd c (digStart (numRd c) p) = 0x30 → digitRun (numRd c) (digStart (numRd c) p) 16 = 1 := by
    rw [hD, hil]; exact hz
  have hm4 : numRd c (digStart (numRd c) p + digitRun (numRd c) (digStart (numRd c) p) 16) = 0x2e := by
    rw [hD, hil]; exact hdot
  refine nf_chunkS1 base k o41 ofl t41 tfail s (numRd c) D il hlt hpc hrun hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 ht41 htf hx13 hx14 ?_ ?_ ?_
  · intro s1 h1pc h1run h1sp hfull h1r h1v
    refine h41 s1 h1pc ⟨h1run, h1sp, fun r hr => h1r r (by have h := nk_not hr; simp [h.2.2.2.1, h.2.2.2.2.2]), fun i _ => h1v i⟩ hfull
      (h1r _ (by simp)) (h1r _ (by simp)) (h1r _ (by simp)) (h1r _ (by simp)) (h1v _)
  · intro s1 h1pc h1run h1sp hne h0 h1r h1v
    have hm := mantS_fail (numRd c) p hm1 hm2 hm3 hm4 (by rw [hD, hil]; exact hne) (by rw [hD, hil]; exact h0)
    exact hfail s1 h1pc ⟨h1run, h1sp, fun r hr => h1r r (by have h := nk_not hr; simp [h.2.2.2.1, h.2.2.2.2.2]), fun i _ => h1v i⟩ hm
  intro s1 h1pc h1run h1sp hne h0 h1x13 h1r h1v
  have hm := mantS_frac (numRd c) p hm1 hm2 hm3 hm4 (by rw [hD, hil]; exact hne) (by rw [hD, hil]; exact h0)
  rw [hD, hil] at hm
  generalize hF : digitRun (numRd c) (D + il + 1) (15 - il) = fl at hne h0 h1x13 hm
  have hdig : ∀ j, j < il + fl → isDigit (skipRd (numRd c) D il j) = true := by
    intro j hj
    unfold skipRd
    by_cases hj' : j < il
    · rw [if_pos hj']; exact digitRun_digit _ _ _ j (by rw [hil]; exact hj')
    · rw [if_neg hj']
      have := digitRun_digit (numRd c) (D + il + 1) (15 - il) (j - il) (by rw [hF]; omega)
      rwa [show D + il + 1 + (j - il) = D + (j + 1) by omega] at this
  refine nf_chunkS2 base (k + 32#64) c entry d s1 (BitVec.ofNat 128 (digitLanes (numRd c) D)) il fl (by omega) h1pc h1run hf8 (nf_f hf9) (nf_f hf10) (nf_f hf11) (nf_f hf12) (nf_f hf13) (nf_f hf14) (nf_f hf15) (nf_f hf16) (nf_f hf17) (nf_f hf18)
    (by rw [h1r _ (by simp)]; exact hx7) h1x13 (by rw [h1r _ (by simp)]; exact hx14) (by rw [h1v]; exact hv2)
    (by rw [h1v]; exact hv18) ?_
  intro s2 X h2pc h2run h2sp hX8 h2x15 h2v1 h2v4 h2r h2v
  have hconv := nf_short_conv (numRd c) D il (il + fl) h1 (by omega) (by omega) hdig X
    (BitVec.ofNat 64 il) hX8 (by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega)
  refine chunkE2 base (k + 76#64) s2 _ (by rw [h2pc, BitVec.add_assoc]; rfl) h2run hf19 (nf_f hf20) (nf_f hf21) (nf_f hf22) (nf_f hf23) (nf_f hf24) h2v4
    (by rw [h2v _ (by decide), h1v]; exact hv21) (by rw [h2v _ (by decide), h1v]; exact hv22)
    (by rw [h2v _ (by decide), h1v]; exact hv23) ?_
  intro s3 h3pc h3run h3sp h3v4 h3r h3v
  refine nf_chunkS4 base (k + 100#64) c entry d s3 _ D (il + fl + 1) _ hwf (by omega)
    (by rw [h3pc, BitVec.add_assoc]; rfl) h3run hf25 (nf_f hf26) (nf_f hf27) (nf_f hf28) (nf_f hf29)
    (by rw [h3r, h2r _ (by simp), h1r _ (by simp)]; exact hx12) (by rw [h3r]; exact h2x15)
    (by rw [h3r, h2r _ (by simp), h1r _ (by simp)]; exact hx21) h3v4 hconv ?_
  intro s4 h4pc h4run h4sp h4x14 h4x12 h4x10 h4r h4v
  rw [decVal_skip] at h4x14
  refine hfrac s4 _ _ _ (by rw [h4pc, BitVec.add_assoc]; rfl) ⟨h4run, by rw [h4sp, h3sp, h2sp, h1sp], ?_, ?_⟩ hm h4x14
    (by rw [h4r _ (by simp), h3r, h2r _ (by simp), h1x13])
    (by rw [h4r _ (by simp), h3r, h2r _ (by simp), h1r _ (by simp)])
    (by rw [h4x12, show D + il + 1 + fl = D + (il + fl + 1) by omega])
    (by rw [h4x10, show D + il + 1 + fl = D + (il + fl + 1) by omega])
    (by rw [h4v, h3v _ (by decide)]; exact h2v1)
  · intro r hr
    have h := nk_not hr
    rw [h4r _ (by simp [h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]), h3r,
      h2r _ (by simp [h.1, h.2.2.2.2.2]), h1r _ (by simp [h.2.2.2.1, h.2.2.2.2.2])]
  · intro i hi
    rw [h4v, h3v _ (by intro e; subst e; simp at hi), h2v _ hi, h1v]

end SimdJson.Stage2.NumFrac
