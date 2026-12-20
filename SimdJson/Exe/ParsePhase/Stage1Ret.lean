import SimdJson.Exe.ParsePhase.Stage2Call
import SimdJson.Exe.ParsePhase.Stack
import SimdJson.Proofs.Stage1Rejects

/-!
# Parse phase: after Stage 1 returns

At `0xd0` with Stage 1's result in `x0`: `-2` (not UTF-8) or `-1` (ends inside a string) go to
`.Lexe_not_json`; otherwise Stage 1's memory is regrouped for Stage 2 (the stack frame back to
bytes, 2,480 of them for Stage 2) and `pp_stage2_seg` takes over.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)

set_option linter.literalFetch false

theorem pp_stack_regroup (sp : BitVec 64) (a b : List (BitVec 8)) (ha : a.length = 3792)
    (hb : b.length = 304) :
    (((sp - 4096#64) ↦ₛ a) ∗ ((sp - 304#64) ↦ₛ b)) =
      (((sp - 4096#64) ↦ₛ (a ++ b).take 1616) ∗
        ((sp - BitVec.ofNat 64 Stage2.stackBytes) ↦ₛ (a ++ b).drop 1616)) := by
  have e1 : sp - 304#64 = sp - 4096#64 + BitVec.ofNat 64 a.length := by rw [ha]; bv_omega
  have e2 : sp - BitVec.ofNat 64 Stage2.stackBytes =
      sp - 4096#64 + BitVec.ofNat 64 ((a ++ b).take 1616).length := by
    simp only [List.length_take, List.length_append, ha, hb]; simp only [Stage2.stackBytes]
    bv_omega
  rw [e1, e2, ← pointsToBytes_append, ← pointsToBytes_append, List.take_append_drop]

theorem pp_reorder2 (CM Fr Ka Pd Tb HA HB Tp Sb G0 : SepProp) :
    ((CM ∗ Fr) ∗ Ka ∗ Pd ∗ Tb ∗ HA ∗ HB ∗ Tp ∗ Sb ∗ G0) =
      (CM ∗ Pd ∗ Tb ∗ Tp ∗ Sb ∗ (Ka ∗ Fr)) ∗ HA ∗ HB ∗ G0 := by
  ac_rfl

theorem pp_reorder3 (CM Pd Tb Tp Sb X1 K2 HA HB G0 : SepProp) :
    ((CM ∗ Pd ∗ Tb ∗ Tp ∗ Sb ∗ (X1 ∗ K2)) ∗ HA ∗ HB ∗ G0) =
      (CM ∗ Pd ∗ Tb ∗ Tp ∗ Sb ∗ K2) ∗ HA ∗ HB ∗ (X1 ∗ G0) := by
  ac_rfl

/-- **After Stage 1.** -/
theorem pp_after_stage1 (h2 : PipelineInExeStatement) (hTS : TapeSizeStatement)
    (hSE : StringsEndStatement)
    (inputs : ProcessInputs) (sf : State) (n : Nat) (w : BitVec 64)
    (od : Nat → BitVec 32) (bd : Nat → BitVec 64) (fr : Stage1.Frame)
    (stkA : List (BitVec 8)) (hstkA : stkA.length = 3792) (G0 : SepProp)
    (hn : n < 2 ^ 31) (hlen : inputs.stdin.length = n)
    (hpc : sf.pc = 0x4000d0#64) (hrun : sf.status = .Running)
    (hx0 : (sf.readReg64 .x0).toInt =
      (if ¬ Stage1.ValidUtf8 (toByteArray inputs.stdin) then -2
       else if Stage1.EndsInsideString (toByteArray inputs.stdin) then -1
       else ((Stage1.referenceIndices (toByteArray inputs.stdin)).size : Int)))
    (hidx : Stage1.HoldsIndices od (Stage1.referenceIndices (toByteArray inputs.stdin)))
    (hbm : Stage1.HoldsBackslashBitmap bd (toByteArray inputs.stdin))
    (hx19 : sf.readReg64 .x19 = ExeLabels.imageEnd) (hx20 : sf.readReg64 .x20 = BitVec.ofNat 64 n)
    (hx21 : sf.readReg64 .x21 = w) (hx23 : sf.readReg64 .x23 = w + 64#64)
    (hx25 : sf.readReg64 .x25 = w + BitVec.ofNat 64 (oIdx n))
    (hx26 : sf.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n))
    (hal : sf.sp &&& 0xf#64 = 0#64) (htr : sf.trace = [])
    (hw : w.toNat + workBytes n ≤ 2 ^ 40) :
    SepWP exeProgram exitSvc sf
      ((Stage1.CallerMemory (pp_s1call inputs n w) od bd
          (firstBsBlockOffset (toByteArray inputs.stdin)) ∗ Stage1.StackFrame sf.sp fr) ∗
        ((sf.sp - 4096#64) ↦ₛ stkA) ∗
        ((ExeLabels.imageEnd + BitVec.ofNat 64 n) ↦ₛ List.replicate 64 0#8) ∗
        (ExeLabels.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗
        ((w + 48#64) ↦₆₄ 0#64) ∗ ((w + 56#64) ↦₆₄ 0#64) ∗
        u64Buf (w + 64#64) (2 * (n + 1)) (fun _ => 0#64) ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ List.replicate (3 * n + 64) 0#8) ∗ G0)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x4000d0#64) pp_decode_0xd0
  have hf1 := pp_fetch (pc := 0x4000d4#64) pp_decode_0xd4
  have hsz : inputs.stdin.length < inputLimit := by unfold inputLimit; omega
  have hs : (toByteArray inputs.stdin).size = n := by rw [pp_toByteArray_size, hlen]
  by_cases hv : Stage1.ValidUtf8 (toByteArray inputs.stdin)
  · by_cases he : Stage1.EndsInsideString (toByteArray inputs.stdin)
    · rw [ite_eq_right (fun h => h hv), ite_eq_left he] at hx0
      have sx0 : sf.readReg64 .x0 = -1#64 := pp_eq_neg1_of_toInt _ hx0
      have hslt2 : (-1#64 : BitVec 64).slt 0#64 = true := by decide
      sym_block 2
      refine pp_not_json inputs _ _ (by simp) (by simp [hrun]) (by simp [htr]) hsz ?_
      rw [Pipeline.stage1_rejects _ he]; rfl
    · rw [ite_eq_right (fun h => h hv), ite_eq_right he] at hx0
      have hle := Stage1.referenceIndices_size_le (toByteArray inputs.stdin)
      have sx0 : sf.readReg64 .x0 =
          BitVec.ofNat 64 (Pipeline.indexCount (pp_s1call inputs n w)) :=
        pp_eq_ofNat_of_toInt _ _ (by simp only [Pipeline.indexCount, pp_s1call]; omega) hx0
      obtain ⟨bs, hbs, hfr⟩ := pp_bytes_of_frame sf.sp fr
      rw [hfr, pp_reorder2, pp_stack_regroup sf.sp stkA bs hstkA hbs, pp_reorder3]
      have hpad : (ExeLabels.imageEnd + BitVec.ofNat 64 n) =
          (pp_s1call inputs n w).buf + BitVec.ofNat 64 (pp_s1call inputs n w).input.size := by
        simp only [pp_s1call, hs]
      rw [hpad]
      refine pp_stage2_seg h2 hTS hSE inputs sf n w od bd (fun _ => 0#64) _ _ 0#64 0#64 _ hn hlen
        hpc hrun sx0 hx19 hx20 hx21 hx23 hx25 hx26 hal htr hw hv ?_ hidx hbm (by simp) ?_
      · simpa using he
      · simp [Stage2.stackBytes, hstkA, hbs]
  · rw [ite_eq_left hv] at hx0
    have sx0 : sf.readReg64 .x0 = -2#64 := BitVec.eq_of_toInt_eq (by rw [hx0]; decide)
    have hslt2 : (-2#64 : BitVec 64).slt 0#64 = true := by decide
    sym_block 2
    exact pp_not_json inputs _ _ (by simp) (by simp [hrun]) (by simp [htr]) hsz
      (pp_reject_utf8 _ hv)

end SimdJson.Exe.ParsePhase
