import SimdJson.Proofs.NumFrac.ChunkF1
import SimdJson.Proofs.NumFrac.ChunkF2
import SimdJson.Proofs.NumFrac.ChunkF3
import SimdJson.Proofs.NumFrac.ChunkF5
import SimdJson.Proofs.NumFrac.LongSig
import SimdJson.Proofs.NumFrac.MantFracLong
import SimdJson.Proofs.NumFrac.ShortGen

/-!
# Number mantissa: the long fraction path (label `41:`), generic in the site offset
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask fastMant Mant)
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

theorem nf_long_gen {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k o9a o9b ofl t9 tfail : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldrSimd .Q128 1#5 (.Offset (.gpr 12#5) 16#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.simdThreeSame true true 0#2 16#5 16#5 1#5 3#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdThreeSame true true 0#2 17#5 7#5 3#5 5#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdImmShift false false 1#4 4#3 16#5 5#5 5#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 5#5 15#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.cbz .W64 false (.gpr 15#5) o9a))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.dataProc1 .W64 .RBIT (.gpr 15#5) (.gpr 15#5)))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 15#5) (.gpr 15#5)))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 15#5) 2 63))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 16#12 false))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 48#12 false))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.moveWide .W32 .MOVZ (.gpr 10#5) 20#16 0))
    (hf12 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.condSelect .W32 .CSINC (.gpr 10#5) (.gpr 10#5) (.gpr 10#5) .NE))
    (hf13 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.addSubShift .W32 .SUBS .xzr (.gpr 15#5) (.gpr 10#5) .LSL 0))
    (hf14 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.bCond .HI o9b))
    (hf15 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.addSubShift .W32 .SUB (.gpr 13#5) (.gpr 15#5) (.gpr 14#5) .LSL 0))
    (hf16 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hf17 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.cbz .W32 false (.gpr 13#5) ofl))
    (hf18 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 15#5) 20#12 false))
    (hf19 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.simdInsDup true false 1#5 1#4 10#5 6#5))
    (hf20 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.simdInsDup true false 1#5 1#4 14#5 7#5))
    (hf21 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 19#5 4#5))
    (hf22 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.simdThreeSame false false 0#2 6#5 16#5 20#5 5#5))
    (hf23 : (machineCode base).fetch (base + (k + 92#64)) =
      some (.simdThreeSame true false 0#2 7#5 7#5 4#5 0#5))
    (hf24 : (machineCode base).fetch (base + (k + 96#64)) =
      some (.simdThreeSame false false 0#2 7#5 7#5 5#5 1#5))
    (hf25 : (machineCode base).fetch (base + (k + 100#64)) =
      some (.simdThreeSame true true 0#2 0#5 16#5 4#5 4#5))
    (hf26 : (machineCode base).fetch (base + (k + 104#64)) =
      some (.simdThreeSame false true 0#2 1#5 16#5 5#5 5#5))
    (hf27 : (machineCode base).fetch (base + (k + 108#64)) =
      some (.simdTbl true 4#5 1#2 false 2#5 4#5))
    (hf28 : (machineCode base).fetch (base + (k + 112#64)) =
      some (.simdTbl false 5#5 1#2 false 2#5 5#5))
    (hf29 : (machineCode base).fetch (base + (k + 116#64)) =
      some (.simdThreeSame true false 0#2 21#5 19#5 4#5 4#5))
    (hf30 : (machineCode base).fetch (base + (k + 120#64)) =
      some (.simdTwoRegMisc true true 0#2 2#5 4#5 4#5))
    (hf31 : (machineCode base).fetch (base + (k + 124#64)) =
      some (.simdThreeSame true false 1#2 22#5 19#5 4#5 4#5))
    (hf32 : (machineCode base).fetch (base + (k + 128#64)) =
      some (.simdTwoRegMisc true true 1#2 2#5 4#5 4#5))
    (hf33 : (machineCode base).fetch (base + (k + 132#64)) =
      some (.simdThreeSame true false 2#2 23#5 19#5 4#5 4#5))
    (hf34 : (machineCode base).fetch (base + (k + 136#64)) =
      some (.simdThreeSame true false 2#2 4#5 23#5 4#5 4#5))
    (hf35 : (machineCode base).fetch (base + (k + 140#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 15#5) .LSL 0))
    (hf36 : (machineCode base).fetch (base + (k + 144#64)) =
      some (.addSubShift .W64 .SUB (.gpr 13#5) .xzr (.gpr 13#5) .LSL 0))
    (hf37 : (machineCode base).fetch (base + (k + 148#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf38 : (machineCode base).fetch (base + (k + 152#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 5#5 10#5))
    (hf39 : (machineCode base).fetch (base + (k + 156#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 14#5) 32 63))
    (hf40 : (machineCode base).fetch (base + (k + 160#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 15#5)))
    (hf41 : (machineCode base).fetch (base + (k + 164#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 10#5) (.gpr 23#5) .xzr))
    (hf42 : (machineCode base).fetch (base + (k + 168#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) 32 47))
    (hf43 : (machineCode base).fetch (base + (k + 172#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 14#5) (.gpr 10#5) (.gpr 22#5) (.gpr 14#5)))
    (hf44 : (machineCode base).fetch (base + (k + 176#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 12#5) 0#64)))
    (ht9a : base + (k + 20#64) + o9a = t9) (ht9b : base + (k + 56#64) + o9b = t9)
    (htf : base + (k + 68#64) + ofl = tfail)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hfull : digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il)
    (hx10 : s.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hx22 : s.readReg64 .x22 = 10000000000000000#64)
    (hx23 : s.readReg64 .x23 = 0x00000001000a0064#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hgen : ∀ s' : State, s'.pc = t9 → NumKeeps s s' → s'.readReg64 .x11 = s.readReg64 .x11 →
      fastMant (numRd c) p = .generic →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = tfail → NumKeeps s s' → fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig f q : Nat), s'.pc = base + (k + 180#64) → NumKeeps s s' →
      fastMant (numRd c) p = .frac true sig f q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)) →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hDp := digStart_le (numRd c) p
  rw [hD] at hDp
  refine nf_chunkF1 base k o9a t9 c entry d s D hwf (by omega) hpc hrun hf0 hf1 hf2 hf3 hf4 hf5 ht9a hx12 hv16 hv17
    ?_ ?_
  · intro s1 h1pc h1run h1sp h16 h1r h1v
    exact hgen s1 h1pc ⟨h1run, h1sp, fun r hr => h1r r (by have h := nk_not hr; simp [h.2.2.2.2.2]),
      h1v⟩ (h1r _ (by simp))
      (mantFL_generic (numRd c) p D il _ hD hil rfl h1 hlt hz hdot hfull (Or.inl h16))
  intro s1 h1pc h1run h1sp hlt2 h1x15 h1v3 h1r h1v2 h1v
  refine nf_chunkF2 base (k + 24#64) o9b ofl t9 tfail s1 (numRd c) D il hlt hlt2 h1pc h1run hf6 (nf_f hf7) (nf_f hf8) (nf_f hf9) (nf_f hf10) (nf_f hf11) (nf_f hf12) (nf_f hf13) (nf_f hf14) (nf_f hf15) (nf_f hf16) (nf_f hf17)
    (by rw [← ht9b, BitVec.add_assoc k]; rfl) (by rw [← htf, BitVec.add_assoc k]; rfl) h1x15
    (by rw [h1r _ (by simp)]; exact hx10) (by rw [h1r _ (by simp)]; exact hx14) ?_ ?_ ?_
  · intro s2 h2pc h2run h2sp hg h2r h2v
    exact hgen s2 h2pc ⟨h2run, by rw [h2sp, h1sp], fun r hr => by
        have h := nk_not hr
        rw [h2r r (by simp [h.1, h.2.2.2.2.2]), h1r r (by simp [h.2.2.2.2.2])],
      fun i hi => by rw [h2v, h1v i hi]⟩ (by rw [h2r _ (by simp), h1r _ (by simp)])
      (mantFL_generic (numRd c) p D il _ hD hil rfl h1 hlt hz hdot hfull (Or.inr hg))
  · intro s2 h2pc h2run h2sp hg hf0 h2r h2v
    exact hfail s2 h2pc ⟨h2run, by rw [h2sp, h1sp], fun r hr => by
        have h := nk_not hr
        rw [h2r r (by simp [h.1, h.2.2.2.1, h.2.2.2.2.2]), h1r r (by simp [h.2.2.2.2.2])],
      fun i hi => by rw [h2v, h1v i hi]⟩
      (mantFL_fail (numRd c) p D il _ hD hil rfl h1 hlt hz hdot hfull (by omega) hg hf0)
  intro s2 h2pc h2run h2sp hg hf0 h2x15 h2x13 h2r h2v
  have hm := mantFL_frac (numRd c) p D il _ hD hil rfl h1 hlt hz hdot hfull (by omega) hg hf0
  have hM : (if numRd c D = 0x30 then 21 else 20) ≤ 21 := by split <;> omega
  generalize hI : digitRun (numRd c) (D + 16) 16 = il2 at hlt2 hg hf0 h2x15 h2x13 hm
  have he2 : 16 + il2 ≤ 21 := by omega
  have hdig : ∀ j, j < 16 + il2 - 1 → isDigit (skipRd (numRd c) D il j) = true := by
    intro j hj
    unfold skipRd
    by_cases hj' : j < il
    · rw [if_pos hj']; exact digitRun_digit _ _ _ j (by rw [hil]; exact hj')
    · rw [if_neg hj']
      by_cases hj15 : j < 15
      · have := digitRun_digit (numRd c) (D + il + 1) (15 - il) (j - il) (by rw [hfull]; omega)
        rwa [show D + il + 1 + (j - il) = D + (j + 1) by omega] at this
      · have := digitRun_digit (numRd c) (D + 16) 16 (j + 1 - 16) (by rw [hI]; omega)
        rwa [show D + 16 + (j + 1 - 16) = D + (j + 1) by omega] at this
  have h0 : 16 + il2 = 21 → digitVal (skipRd (numRd c) D il 0) = 0 := by
    intro he
    have hd0 : numRd c D = 0x30 := by
      by_cases h : numRd c D = 0x30
      · exact h
      · rw [if_neg h] at hg; omega
    unfold skipRd
    rw [if_pos (by omega), Nat.add_zero, hd0]
    rfl
  refine nf_chunkF3 base (k + 72#64) s2 (BitVec.ofNat 128 (digitLanes (numRd c) D))
    (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16))) (16 + il2) il (by omega)
    (by rw [h2pc, BitVec.add_assoc]; rfl) h2run hf18 (nf_f hf19) (nf_f hf20) (nf_f hf21) (nf_f hf22) (nf_f hf23) (nf_f hf24) (nf_f hf25) (nf_f hf26) (nf_f hf27) (nf_f hf28) h2x15
    (by rw [h2r _ (by simp), h1r _ (by simp)]; exact hx14) (by rw [h2v, h1v2]; exact hv2)
    (by rw [h2v]; exact h1v3) (by rw [h2v, h1v _ (by decide)]; exact hv19)
    (by rw [h2v, h1v _ (by decide)]; exact hv20) ?_
  intro s3 X h3pc h3run h3sp hX8 h3v4 h3v5 h3r h3v
  have hY : (BitVec.ofNat 64 il).truncate 8 = BitVec.ofNat 8 il := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hlo := nf_long_lo (numRd c) D il (16 + il2) hlt (by omega) he2 hdig X _ hX8 hY
    (vecPair (BitVec.ofNat 128 (digitLanes (numRd c) D))
      (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)))) (by simp [vecPair]) (by simp [vecPair])
  have hhi := nf_long_hi (numRd c) D il (16 + il2) hlt (by omega) he2 hdig X _ hX8 hY
    (vecPair (BitVec.ofNat 128 (digitLanes (numRd c) D))
      (BitVec.ofNat 128 (digitLanes (numRd c) (D + 16)))) (by simp [vecPair]) (by simp [vecPair])
  refine chunkE2 base (k + 116#64) s3 _ (by rw [h3pc, BitVec.add_assoc]; rfl) h3run hf29 (nf_f hf30) (nf_f hf31) (nf_f hf32) (nf_f hf33) (nf_f hf34) h3v4
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide)]; exact hv21)
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide)]; exact hv22)
    (by rw [h3v _ (by decide), h2v, h1v _ (by decide)]; exact hv23) ?_
  intro s4 h4pc h4run h4sp h4v4 h4r h4v
  refine nf_chunkF5 base (k + 140#64) c entry d s4 _ _ D (16 + il2) (16 + il2 - il - 1) _ _ hwf
    (by omega) (by rw [h4pc, BitVec.add_assoc]; rfl) h4run hf35 (nf_f hf36) (nf_f hf37) (nf_f hf38) (nf_f hf39) (nf_f hf40) (nf_f hf41) (nf_f hf42) (nf_f hf43) (nf_f hf44)
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)]; exact hx12)
    (by rw [h4r, h3r _ (by simp)]; exact h2x15) (by rw [h4r, h3r _ (by simp)]; exact h2x13)
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)]; exact hx21) _ _
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)]; exact hx22)
    (by rw [h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)]; exact hx23) rfl rfl h4v4
    (by rw [h4v _ (by decide)]; exact h3v5) hlo hhi ?_
  intro s5 h5pc h5run h5sp h5x14 h5x13 h5x12 h5x10 h5r h5v
  have hsig := nf_long_sig (numRd c) D il (16 + il2) (by omega) he2 h0
  have hs2 : decVal (skipRd (numRd c) D il) 0 (16 + il2 - 1) =
      decVal (numRd c) D il * 10 ^ (16 + il2 - il - 1) +
        decVal (numRd c) (D + il + 1) (16 + il2 - il - 1) := by
    rw [show 16 + il2 - 1 = il + (16 + il2 - il - 1) by omega, decVal_skip]
  refine hfrac s5 _ _ _ (by rw [h5pc, BitVec.add_assoc]; rfl) ⟨h5run, by rw [h5sp, h4sp, h3sp, h2sp, h1sp], ?_, ?_⟩ hm
    (by rw [h5x14, hsig, hs2]) h5x13
    (by rw [h5r _ (by simp), h4r, h3r _ (by simp), h2r _ (by simp), h1r _ (by simp)])
    (by rw [h5x12, Nat.add_assoc]) (by rw [h5x10, Nat.add_assoc])
  · intro r hr
    have h := nk_not hr
    rw [h5r _ (by simp [h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]), h4r,
      h3r _ (by simp [h.1]), h2r _ (by simp [h.1, h.2.2.2.1, h.2.2.2.2.2]),
      h1r _ (by simp [h.2.2.2.2.2])]
  · intro i hi
    rw [h5v, h4v _ (by intro e; subst e; simp at hi), h3v _ hi, h2v, h1v _ hi]

end SimdJson.Stage2.NumFrac
