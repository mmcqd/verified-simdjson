import ProofLib.GenDecodes
import SimdJson.Exe.Interface

/-!
# Read phase: fetching the driver's instructions

`exeProgram` is built from `exeDriverWords ++ stage1Words ++ exeGapWords ++ stage2Words ++
exeTailWords`. The
driver is the first 104 words (416 bytes); a fetch at an offset inside it only looks at those
bytes, so the fetch lemmas go through a `WordTree` of the driver words alone and never unfold
the kernels' words.
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

/-- Balanced `WordTree` for the driver's 104 words. -/
def driverTree : WordTree := WordTree.ofWords exeDriverWords

/-- The driver alone, at the same base. -/
def driverProg : Program := Program.ofWords ExeLabels.textBase exeDriverWords (svc := syscalls)

set_option maxRecDepth 100000 in
theorem driverProg_code_eq : driverProg.code = driverTree.toBytes := by rfl_kernel

set_option maxRecDepth 100000 in
theorem driverTree_size : driverTree.checkSize? = some 104 := by rfl_kernel

set_option maxRecDepth 100000 in
theorem driverBytes_length : (exeDriverWords.flatMap Program.wordToBytesLE).length = 416 := by
  rfl_kernel

private theorem cons4_of_length {α : Type} (l : List α) (h : 4 ≤ l.length) :
    ∃ b0 b1 b2 b3 t, l = b0 :: b1 :: b2 :: b3 :: t := by
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: t, _ => exact ⟨b0, b1, b2, b3, t, rfl⟩

theorem exeProgram_code :
    exeProgram.code = exeDriverWords.flatMap Program.wordToBytesLE ++
      (stage1Words.flatMap Program.wordToBytesLE ++ exeGapWords.flatMap Program.wordToBytesLE ++
        stage2Words.flatMap Program.wordToBytesLE ++ exeTailWords.flatMap Program.wordToBytesLE) := by
  show (exeDriverWords ++ stage1Words ++ exeGapWords ++ stage2Words ++ exeTailWords).flatMap
    Program.wordToBytesLE = _
  simp only [List.flatMap_append, List.append_assoc]

theorem readWordOff_transfer {off : Nat} (hoff : off + 4 ≤ 416) :
    exeProgram.readWordOff off = driverProg.readWordOff off := by
  unfold Program.readWordOff
  split
  · rfl
  · have hle : off ≤ (exeDriverWords.flatMap Program.wordToBytesLE).length := by
      rw [driverBytes_length]; omega
    rw [exeProgram_code, List.drop_append_of_le_length hle]
    show _ = (match (exeDriverWords.flatMap Program.wordToBytesLE).drop off with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none)
    have h4 : 4 ≤ ((exeDriverWords.flatMap Program.wordToBytesLE).drop off).length := by
      rw [List.length_drop, driverBytes_length]; omega
    obtain ⟨b0, b1, b2, b3, t, ht⟩ := cons4_of_length _ h4
    rw [ht]
    rfl

theorem exe_hook_none (k : Nat) : exeProgram.hookAtOff? k = none :=
  hookAtOff?_eq_none_of_isNone (fun _ => rfl) (fun _ => rfl) _

theorem driver_hook_none (k : Nat) : driverProg.hookAtOff? k = none :=
  hookAtOff?_eq_none_of_isNone (fun _ => rfl) (fun _ => rfl) _

/-- Fetching from `exeProgram` at `textBase + off` inside the driver, given the decode equation
    produced by `gen_decodes driverTree rp …`. -/
theorem rp_fetch {off : Nat} {inst : Instr} {pc : BitVec 64}
    (h : driverTree.fetchDecodeAt off = some inst)
    (hpc : ExeLabels.textBase + BitVec.ofNat 64 off = pc := by decide)
    (hoff : off + 4 ≤ 416 := by decide) :
    exeProgram.fetch pc = some inst := by
  have hd := fetch_of_wordTree (prog := driverProg) 104 driverProg_code_eq driverTree_size h
    (by omega)
  subst hpc
  have hsub : (ExeLabels.textBase + BitVec.ofNat 64 off - ExeLabels.textBase).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Program.fetch Program.externAt? at hd ⊢
  have hb1 : exeProgram.base = ExeLabels.textBase := rfl
  have hb2 : driverProg.base = ExeLabels.textBase := rfl
  rw [hb1, hsub, exe_hook_none, readWordOff_transfer hoff]
  rw [hb2, hsub, driver_hook_none] at hd
  exact hd

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes driverTree rp [0x0 → 0x64]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes driverTree rp [0x13c → 0x170]

end SimdJson.Exe.ReadPhase
