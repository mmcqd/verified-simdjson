import SimdJson.Exe.ParsePhase.WalkString
import SimdJson.Exe.ParsePhase.WalkNum

/-!
# Parse phase: `.Lexe_used` (how much of the string buffer is in use)

`pp_walk`: from `ExeLabels.used` with `x0 = n`, `x23` the tape and `x26` the string buffer, if
`stringsEnd (Stage2.tapeImage f str n) = some e` then the routine returns to `x30` with
`x27 = e`, the memory assertion as it was, and everything but `x10`–`x15`, `x27` and the flags
unchanged (`WalkPost`). The memory assertion `P` only has to let the walk read the first `n`
tape words (`hT`) and four bytes at any offset inside the string buffer (`hS`).

The loop (`pp_walk_loop`) goes by induction on the walk's fuel; each iteration is one of
`pp_walk_exit`, `pp_walk_string`, `pp_walk_number`, `pp_walk_other`, chosen as
`stringsEndFrom` unfolds.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Format SimdJson.Generated

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*])

theorem pp_holds_size {t : TapeImage} {v : DomValue} (h : t.Holds v) : 3 ≤ t.words.size := by
  unfold TapeImage.Holds decodeTape at h
  dsimp only at h
  by_cases hc : t.words.size < 3
  · rw [if_pos hc] at h
    exact absurd h (by simp)
  · omega

theorem pp_addr_toNat (tape : BitVec 64) (j : Nat) (h : tape.toNat + j < 2 ^ 64) :
    (tape + BitVec.ofNat 64 j).toNat = tape.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

theorem pp_ule_addr (tape : BitVec 64) (j k : Nat) (hj : tape.toNat + j < 2 ^ 64)
    (hk : tape.toNat + k < 2 ^ 64) :
    (tape + BitVec.ofNat 64 j).ule (tape + BitVec.ofNat 64 k) = decide (j ≤ k) := by
  rw [BitVec.ule, pp_addr_toNat _ _ hj, pp_addr_toNat _ _ hk]
  by_cases h : j ≤ k
  · simp [h]
  · simp [h]

theorem pp_tagString_toNat : Tape.tagString.toNat = 34 := rfl
theorem pp_tagInt_toNat : Tape.tagInt.toNat = 0x6c := rfl
theorem pp_tagUInt_toNat : Tape.tagUInt.toNat = 0x75 := rfl
theorem pp_tagDouble_toNat : Tape.tagDouble.toNat = 0x64 := rfl

/-- **The loop.** -/
theorem pp_walk_loop (s0 : State) (P : SepProp) (tape strb : BitVec 64) (f : Nat → BitVec 64)
    (str : List (BitVec 8)) (n : Nat)
    (hT : ∀ i, i < n → SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P (f i))
    (hS : ∀ off, off + 4 ≤ str.length → SepLoad32 (strb + BitVec.ofNat 64 off) P
      (pack32 (str.getD off 0#8) (str.getD (off + 1) 0#8) (str.getD (off + 2) 0#8)
        (str.getD (off + 3) 0#8)))
    (h26 : s0.readReg64 .x26 = strb) (htape : tape.toNat + 8 * n < 2 ^ 64) :
    ∀ fuel i acc (u : State) e, WalkAt s0 tape n i acc u → i ≤ n → acc < 2 ^ 60 →
      stringsEndFrom (Stage2.tapeImage f str n) (n - 1) fuel i acc = some e →
      SepWP exeProgram (s0.readReg64 .x30) u P (WalkPost s0 P e) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc u e hu hi hacc hse
    by_cases hstop : n - 1 ≤ i
    · rw [pp_sef_stop _ _ _ _ _ hstop] at hse
      cases hse
      exact pp_walk_exit s0 u P tape n i acc hu
        (by rw [pp_ule_addr _ _ _ (by omega) (by omega)]; simp; omega)
    · rw [pp_sef_zero _ _ _ _ (by omega)] at hse
      exact absurd hse (by simp)
  | succ fuel ih =>
    intro i acc u e hu hi hacc hse
    by_cases hstop : n - 1 ≤ i
    · rw [pp_sef_stop _ _ _ _ _ hstop] at hse
      cases hse
      exact pp_walk_exit s0 u P tape n i acc hu
        (by rw [pp_ule_addr _ _ _ (by omega) (by omega)]; simp; omega)
    have hlt : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) =
        false := by
      rw [pp_ule_addr _ _ _ (by omega) (by omega)]; simp; omega
    have hl := hT i (by omega)
    rw [pp_sef_succ _ _ _ _ _ (UInt64.ofBitVec (f i)) (by omega)
      (pp_tapeImage_word f str n i (by omega))] at hse
    cases hstr : (Tape.tag (UInt64.ofBitVec (f i)) == Tape.tagString)
    · -- not a string
      have hs : f i >>> 56 ≠ 34#64 := by
        rw [pp_tag_beq, pp_tagString_toNat] at hstr
        intro h; rw [h] at hstr; exact absurd hstr (by decide)
      rw [if_neg (by rw [hstr]; decide)] at hse
      rw [pp_tag_beq, pp_tag_beq, pp_tag_beq, pp_tagInt_toNat, pp_tagUInt_toNat,
        pp_tagDouble_toNat] at hse
      cases hnum : (f i >>> 56 == 0x6c#64 || f i >>> 56 == 0x75#64 || f i >>> 56 == 0x64#64)
      · have hnum' : (f i >>> 56 == BitVec.ofNat 64 0x6c || f i >>> 56 == BitVec.ofNat 64 0x75 ||
            f i >>> 56 == BitVec.ofNat 64 0x64) = false := hnum
        rw [hnum'] at hse
        exact pp_walk_other s0 u P tape (f i) n i acc hu hlt hl hs hnum
          (fun u' hu' => ih (i + 1) acc u' e hu' (by omega) hacc hse)
      · have hnum' : (f i >>> 56 == BitVec.ofNat 64 0x6c || f i >>> 56 == BitVec.ofNat 64 0x75 ||
            f i >>> 56 == BitVec.ofNat 64 0x64) = true := hnum
        rw [hnum', if_pos rfl] at hse
        exact pp_walk_number s0 u P tape (f i) n i acc hu hlt hl hs hnum
          (fun u' hu' => ih (i + 2) acc u' e hu' (by omega) hacc hse)
    · -- a string
      have hs : f i >>> 56 = 34#64 := by
        rw [pp_tag_beq, pp_tagString_toNat] at hstr
        exact beq_iff_eq.mp hstr
      obtain ⟨len, hlen, hse'⟩ := pp_sef_string _ _ _ _ _ _ _ hstr hse
      rw [pp_payload] at hlen hse'
      obtain ⟨hoff, hlen32, hv⟩ := pp_u32At f str n _ len hlen
      have hoff56 : (f i &&& 0xffffffffffffff#64).toNat < 2 ^ 56 := by
        rw [BitVec.toNat_and]
        exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hl2 := hS _ hoff
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hl2
      exact pp_walk_string s0 u P tape strb (f i) _ n i acc len hu hlt hl hs h26 hl2 hv
        (by omega) (by omega)
        (fun u' hu' => ih (i + 1) _ u' e hu' (by omega) (by omega) hse')

/-- **`.Lexe_used`**, from its entry. -/
theorem pp_walk (s0 : State) (P : SepProp) (tape strb : BitVec 64) (f : Nat → BitVec 64)
    (str : List (BitVec 8)) (n e : Nat)
    (hpc : s0.pc = ExeLabels.used) (hrun : s0.status = .Running)
    (h0 : s0.readReg64 .x0 = BitVec.ofNat 64 n) (h23 : s0.readReg64 .x23 = tape)
    (h26 : s0.readReg64 .x26 = strb)
    (hT : ∀ i, i < n → SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P (f i))
    (hS : ∀ off, off + 4 ≤ str.length → SepLoad32 (strb + BitVec.ofNat 64 off) P
      (pack32 (str.getD off 0#8) (str.getD (off + 1) 0#8) (str.getD (off + 2) 0#8)
        (str.getD (off + 3) 0#8)))
    (hn : 1 ≤ n) (htape : tape.toNat + 8 * n < 2 ^ 64)
    (he : stringsEnd (Stage2.tapeImage f str n) = some e) :
    SepWP exeProgram (s0.readReg64 .x30) s0 P (WalkPost s0 P e) := by
  have hf0 := pp_fetch_tail (pc := 0x403c90#64) ppt_decode_0x0
  have hf1 := pp_fetch_tail (pc := 0x403c94#64) ppt_decode_0x4
  have hf2 := pp_fetch_tail (pc := 0x403c98#64) ppt_decode_0x8
  have hf3 := pp_fetch_tail (pc := 0x403c9c#64) ppt_decode_0xc
  have hf4 := pp_fetch_tail (pc := 0x403ca0#64) ppt_decode_0x10
  have hf5 := pp_fetch_tail (pc := 0x403ca4#64) ppt_decode_0x14
  unfold stringsEnd at he
  rw [pp_tapeImage_words_size] at he
  have hloop := pp_walk_loop s0 P tape strb f str n hT hS h26 htape n 1 0
  have e11 : tape + BitVec.ofNat 64 n <<< 3 - 8#64 = tape + BitVec.ofNat 64 (8 * (n - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have hn' : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [pp_addr_toNat _ _ (by omega)]
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, hn']
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have e10 : tape + 8#64 = tape + BitVec.ofNat 64 (8 * 1) := rfl
  generalize hX : s0.readReg64 .x30 = X at *
  generalize exeProgram = prog at *
  sym_block 6
  refine hloop _ e ⟨by simp, by simp [hrun], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by omega) (by omega) he
  · regs_simp [h23, e10]
  · regs_simp [h23, h0, e11]
  · regs_simp []
  · regs_simp []
  · regs_simp []
  · simp
  · simp
  · intro r hr
    obtain ⟨n10, n11, n12, n13, n14, n15, n27⟩ := pp_not_clobber hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n11,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n15,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n27]

end SimdJson.Exe.ParsePhase
