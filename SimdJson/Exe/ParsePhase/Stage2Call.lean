import SimdJson.Exe.ParsePhase.Writes

/-!
# Parse phase: the Stage 2 call

From `0xd0` (Stage 1 returned `k ≥ 0` indices): call `_simdjson_stage2` through
`PipelineInExeStatement`; a negative result goes to `.Lexe_not_json`, otherwise
`StringsEndStatement` gives the end `e` of the strings in use and the result is written
(`pp_writes`).
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)

set_option linter.literalFetch false

theorem pp_eq_ofNat_of_toInt (x : BitVec 64) (k : Nat) (hk : k < 2 ^ 62) (h : x.toInt = k) :
    x = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [pp_ofNat_toNat (by omega)]
  have := BitVec.toInt_eq_toNat_cond x
  split at this <;> omega

theorem pp_eq_neg1_of_toInt (x : BitVec 64) (h : x.toInt = -1) : x = -1#64 :=
  BitVec.eq_of_toInt_eq (by rw [h]; decide)

theorem pp_slt_zero (K : BitVec 64) (h1 : K.toNat < 2 ^ 62) : K.slt 0#64 = false := by
  have h1' : K < 0x4000000000000000#64 := by bv_omega
  clear h1
  bv_decide

theorem pp_reorder1 (RO I T S X L HA HB G : SepProp) :
    ((RO ∗ (I ∗ T ∗ S ∗ X) ∗ L) ∗ (HA ∗ HB ∗ G)) = (HA ∗ HB ∗ T ∗ S ∗ (RO ∗ I ∗ X ∗ L ∗ G)) := by
  ac_rfl

/-- The Stage 2 call that `PipelineInExeStatement` is applied to. -/
def pp_extra (n : Nat) (w : BitVec 64) : Pipeline.Extra where
  padding := List.replicate 64 0#8
  tape := w + 64#64
  tapeCap := 2 * (n + 1)
  strbuf := w + BitVec.ofNat 64 (oStr n)
  tables := ExeLabels.tables

/-- The Stage 1 call the program makes, for an input of `n` bytes and the work area at `w`. -/
def pp_s1call (inputs : ProcessInputs) (n : Nat) (w : BitVec 64) : Stage1.Call where
  input := toByteArray inputs.stdin
  buf := ExeLabels.imageEnd
  out := w + BitVec.ofNat 64 (oIdx n)
  outCap := n + 16
  lut := ExeLabels.lut
  extra := w
  bitmap := w + BitVec.ofNat 64 (oBm n)
  bitmapCap := n / 64 + 2

theorem pp_s1call_wf (inputs : ProcessInputs) (n : Nat) (w : BitVec 64) (hn : n < 2 ^ 31)
    (hlen : inputs.stdin.length = n) : (pp_s1call inputs n w).WellFormed := by
  have hs : (pp_s1call inputs n w).input.size = n := by
    simp only [pp_s1call, pp_toByteArray_size, hlen]
  refine ⟨by rw [hs]; omega, by rw [hs]; simp [pp_s1call]; omega, by rw [hs]; simp [pp_s1call],
    by simp only [Stage1.blockCount, hs]; simp [pp_s1call]; omega⟩

/-- **The Stage 2 call and what follows it.** -/
theorem pp_stage2_seg (h2 : PipelineInExeStatement) (hTS : TapeSizeStatement)
    (hSE : StringsEndStatement)
    (inputs : ProcessInputs) (t : State) (n : Nat) (w : BitVec 64)
    (outData : Nat → BitVec 32) (bitmapData tapeData : Nat → BitVec 64)
    (strData stackData : List (BitVec 8)) (A B : BitVec 64) (G : SepProp)
    (hn : n < 2 ^ 31) (hlen : inputs.stdin.length = n)
    (hpc : t.pc = 0x4000d0#64) (hrun : t.status = .Running)
    (hx0 : t.readReg64 .x0 = BitVec.ofNat 64 (Pipeline.indexCount (pp_s1call inputs n w)))
    (hx19 : t.readReg64 .x19 = ExeLabels.imageEnd) (hx20 : t.readReg64 .x20 = BitVec.ofNat 64 n)
    (hx21 : t.readReg64 .x21 = w) (hx23 : t.readReg64 .x23 = w + 64#64)
    (hx25 : t.readReg64 .x25 = w + BitVec.ofNat 64 (oIdx n))
    (hx26 : t.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n))
    (hal : t.sp &&& 0xf#64 = 0#64) (htr : t.trace = [])
    (hw : w.toNat + workBytes n ≤ 2 ^ 40)
    (hutf : isValidUtf8 (toByteArray inputs.stdin) = true)
    (hcl : (stage1IndexGlobal (toByteArray inputs.stdin)).unclosedString = false)
    (hidx : Stage1.HoldsIndices outData (Stage1.referenceIndices (toByteArray inputs.stdin)))
    (hbm : Stage1.HoldsBackslashBitmap bitmapData (toByteArray inputs.stdin))
    (hstr : strData.length = 3 * n + 64) (hstk : stackData.length = Stage2.stackBytes) :
    SepWP exeProgram exitSvc t
      (Pipeline.CallerMemory (pp_s1call inputs n w) (pp_extra n w) t.sp outData bitmapData
          tapeData strData stackData ∗ ((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ G)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hs : (toByteArray inputs.stdin).size = n := by rw [pp_toByteArray_size, hlen]
  have hkle : Pipeline.indexCount (pp_s1call inputs n w) ≤ n := by
    have := Stage1.referenceIndices_size_le (toByteArray inputs.stdin)
    simp only [Pipeline.indexCount, pp_s1call]; omega
  have hf0 := pp_fetch (pc := 0x4000d0#64) pp_decode_0xd0
  have hf1 := pp_fetch (pc := 0x4000d4#64) pp_decode_0xd4
  have hf2 := pp_fetch (pc := 0x4000d8#64) pp_decode_0xd8
  have hf3 := pp_fetch (pc := 0x4000dc#64) pp_decode_0xdc
  have hf4 := pp_fetch (pc := 0x4000e0#64) pp_decode_0xe0
  have hf5 := pp_fetch (pc := 0x4000e4#64) pp_decode_0xe4
  have hf6 := pp_fetch (pc := 0x4000e8#64) pp_decode_0xe8
  have hf7 := pp_fetch (pc := 0x4000ec#64) pp_decode_0xec
  have hf8 := pp_fetch (pc := 0x4000f0#64) pp_decode_0xf0
  have hf9 := pp_fetch (pc := 0x4000f4#64) pp_decode_0xf4
  have hf10 := pp_fetch (pc := 0x4000f8#64) pp_decode_0xf8
  have hf11 := pp_fetch (pc := 0x4000fc#64) pp_decode_0xfc
  have hf12 := pp_fetch (pc := 0x400100#64) pp_decode_0x100
  have hslt : (BitVec.ofNat 64 (Pipeline.indexCount (pp_s1call inputs n w))).slt 0#64 = false :=
    pp_slt_zero _ (by rw [pp_ofNat_toNat (by omega)]; omega)
  generalize hsp : t.sp = sp0 at *
  sym_block 10
  refine pp_step_bl (by simp) (by simp [hrun]) hf10 ?_
  have hwf := pp_s1call_wf inputs n w hn hlen
  have hout : (pp_s1call inputs n w).out.toNat = w.toNat + oIdx n := by
    simp only [pp_s1call]
    rw [BitVec.toNat_add, pp_ofNat_toNat (by unfold oIdx oBm; omega)]
    exact Nat.mod_eq_of_lt (by unfold oIdx oBm workBytes at *; omega)
  have hidxwrap : (pp_s1call inputs n w).out.toNat +
      4 * (Pipeline.indexCount (pp_s1call inputs n w) + 8) < 2 ^ 64 := by
    rw [hout]; unfold oIdx oBm workBytes at *; omega
  have hs' : (pp_s1call inputs n w).input.size = n := hs
  have hent := fun (e : State) => h2 (pp_s1call inputs n w) (pp_extra n w) e outData bitmapData
    tapeData strData stackData hwf hutf hcl hidx hbm (by simp [pp_extra])
    (by rw [hs']; simp [pp_s1call]; omega) hidxwrap
    (by simp only [pp_extra]; omega)
    (by simp only [Stage1.blockCount, hs']; simp [pp_s1call]; omega)
    (by rw [hstr, hs']) hstk
  refine pp_call (F := ((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ G) (hent _ ?_) ?_ ?_
  · refine ⟨by simp, by simp [hrun], by simp [hsp, hal], by simp [Pipeline.stage2Call, pp_s1call],
      by simp [Pipeline.stage2Call, hs'], by simp [Pipeline.stage2Call, pp_s1call],
      by simp [Pipeline.stage2Call, Pipeline.indexCount, pp_s1call],
      by simp [Pipeline.stage2Call, pp_extra], by simp [Pipeline.stage2Call, pp_extra],
      by simp [Pipeline.stage2Call, pp_s1call], by simp [Pipeline.stage2Call, pp_extra]⟩
  · have e : ∀ x : State, x.sp = sp0 → Pipeline.CallerMemory (pp_s1call inputs n w) (pp_extra n w)
        sp0 outData bitmapData tapeData strData stackData ∗ ((w + 48#64) ↦₆₄ A) ∗
          ((w + 56#64) ↦₆₄ B) ∗ G ⊢
        Pipeline.CallerMemory (pp_s1call inputs n w) (pp_extra n w) x.sp outData bitmapData
          tapeData strData stackData ∗ ((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ G := by
      intro x hx; rw [hx]; exact Entails.refl _
    exact e _ (by simp [hsp])
  · intro sf P₀ hpc' hrun' ⟨idx', tape', str', stk', hent0, hslen, _, hcorr, _, hregs, hpf⟩
    have spc : sf.pc = 0x4000fc#64 := by rw [hpc']; simp
    have sx20 : sf.readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [hregs.gprs _ (by simp)]; simp [hx20]
    have sx21 : sf.readReg64 .x21 = w := by rw [hregs.gprs _ (by simp)]; simp [hx21]
    have sx26 : sf.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n) := by
      rw [hregs.gprs _ (by simp)]; simp [hx26]
    have sx23 : sf.readReg64 .x23 = w + 64#64 := by
      rw [hregs.gprs _ (by simp)]; simp [hx23]
    have str0 : sf.trace = [] := by rw [hpf.2.1]; simp [htr]
    clear hpc' hregs hpf
    unfold Stage2Correct at hcorr
    have hsz : inputs.stdin.length < inputLimit := by unfold inputLimit; omega
    split at hcorr
    · rename_i v hres
      obtain ⟨nw, hret, hhold⟩ := hcorr
      have hTS' := hTS _ _ _ (by rw [hs']; unfold inputLimit; omega) hres hhold
      simp only [Stage2.tapeImage, Array.size_map, Array.size_range] at hTS'
      have hnw : nw ≤ 2 * (n + 1) := by
        have := Stage1.referenceIndices_size_le (toByteArray inputs.stdin)
        simp only [pp_s1call] at hTS'; omega
      have sx0 : sf.readReg64 .x0 = BitVec.ofNat 64 nw :=
        pp_eq_ofNat_of_toInt _ nw (by omega) hret
      have hslt2 : (BitVec.ofNat 64 nw).slt 0#64 = false :=
        pp_slt_zero _ (by rw [pp_ofNat_toNat (by omega)]; omega)
      have hsize : (Stage2.tapeImage tape' str' nw).words.size < 2 ^ 56 := by
        rw [pp_tapeImage_words_size]; omega
      obtain ⟨e, hse, hele, hhold'⟩ := hSE _ v hsize hhold
      have hnw1 : 1 ≤ nw := by
        have := pp_holds_size hhold; rw [pp_tapeImage_words_size] at this; omega
      have he : e ≤ str'.length := by
        simpa [Stage2.tapeImage, ByteArray.size] using hele
      sym_block 2
      refine SepWP.weaken_pre (sepConj_mono_left hent0) ?_
      unfold Stage2.WritableMemory
      simp only [Pipeline.stage2Call, pp_extra]
      rw [pp_reorder1]
      have hstr' : str'.length = 3 * n + 64 := by rw [hslen, hs']
      refine pp_writes inputs _ n nw e w tape' str' A B _ v ?_ ?_ ?_ ?_ ?_ ?_ hn hnw hnw1 hstr' hw
        ?_ hsz hres hse he hhold'
      · simp
      · simp [hrun']
      · simp [sx0]
      · simp [sx21]
      · simp [sx23]
      · simp [sx26]
      · simp [str0]
    · rename_i hres
      have sx0 : sf.readReg64 .x0 = -1#64 := pp_eq_neg1_of_toInt _ hcorr
      have hslt2 : (-1#64 : BitVec 64).slt 0#64 = true := by decide
      sym_block 2
      exact pp_not_json inputs _ _ (by simp) (by simp [hrun']) (by simp [str0]) hsz hres

end SimdJson.Exe.ParsePhase
