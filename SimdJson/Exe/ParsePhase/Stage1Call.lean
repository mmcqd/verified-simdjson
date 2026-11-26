import SimdJson.Exe.ParsePhase.Stage1Ret

/-!
# Parse phase: the Stage 1 call

From the return of `bl .Lexe_brk` (`0x98`): lay out the work area, set `extra[0]`, call
`_simdjson_stage1_lut` through `Stage1InExeStatement` with the work area's pieces and a stack
frame carved from the owned stack bytes, then `pp_after_stage1`.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf extraMem)
open SimdJson.Proofs.FlattenAsm (u32Buf stage1LutMem)

set_option linter.literalFetch false

theorem pp_shl_ofNat (x k s : Nat) (h : x * 2 ^ s < 2 ^ 64) (h2 : x < 2 ^ 64) (hx : x = k) :
    BitVec.ofNat 64 k <<< s = BitVec.ofNat 64 (k * 2 ^ s) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, pp_ofNat_toNat h2, pp_ofNat_toNat h,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

theorem pp_addr24 (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 31) :
    w + 64#64 + (BitVec.ofNat 64 n + 1#64) <<< 4 = w + BitVec.ofNat 64 (oBm n) := by
  rw [show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) by rw [BitVec.ofNat_add],
    pp_shl_ofNat (n + 1) (n + 1) 4 (by omega) (by omega) rfl, BitVec.add_assoc,
    show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
  unfold oBm; congr 2; simp only [Nat.reducePow]; omega

theorem pp_addr25 (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 31) :
    w + BitVec.ofNat 64 (oBm n) + (BitVec.ofNat 64 (n / 64) + 2#64) <<< 3 =
      w + BitVec.ofNat 64 (oIdx n) := by
  rw [show BitVec.ofNat 64 (n / 64) + 2#64 = BitVec.ofNat 64 (n / 64 + 2) by
      rw [BitVec.ofNat_add],
    pp_shl_ofNat (n / 64 + 2) (n / 64 + 2) 3 (by omega) (by omega) rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  unfold oIdx; congr 2; simp only [Nat.reducePow]; omega

theorem pp_addr26 (w : BitVec 64) (n : Nat) (hn : n < 2 ^ 31) :
    w + BitVec.ofNat 64 (oIdx n) + (BitVec.ofNat 64 n + 16#64) <<< 2 =
      w + BitVec.ofNat 64 (oStr n) := by
  rw [show BitVec.ofNat 64 n + 16#64 = BitVec.ofNat 64 (n + 16) by rw [BitVec.ofNat_add],
    pp_shl_ofNat (n + 16) (n + 16) 2 (by omega) (by omega) rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold oStr; congr 2; simp only [Nat.reducePow]; omega

theorem pp_stk_split (sp : BitVec 64) (stk : List (BitVec 8)) (h : stk.length = 4096) :
    ((sp - 4096#64) ↦ₛ stk) =
      ((sp - 4096#64) ↦ₛ stk.take 3792) ∗ ((sp - 304#64) ↦ₛ stk.drop 3792) := by
  have hl : (stk.take 3792).length = 3792 := by rw [List.length_take]; omega
  have e : sp - 4096#64 + BitVec.ofNat 64 (stk.take 3792).length = sp - 304#64 := by
    rw [hl]; bv_omega
  have h1 := pointsToBytes_append (sp - 4096#64) (stk.take 3792) (stk.drop 3792)
  rw [List.take_append_drop, e] at h1
  exact h1

theorem pp_buf_split (B : BitVec 64) (l : List (BitVec 8)) (S : Nat) (h : l.length + 64 ≤ S) :
    (B ↦ₛ (l ++ List.replicate (S - l.length) 0#8)) =
      (B ↦ₛ l) ∗ ((B + BitVec.ofNat 64 l.length) ↦ₛ List.replicate 64 0#8) ∗
        ((B + BitVec.ofNat 64 l.length + 64#64) ↦ₛ List.replicate (S - l.length - 64) 0#8) := by
  have e : List.replicate (S - l.length) 0#8 =
      List.replicate 64 0#8 ++ List.replicate (S - l.length - 64) 0#8 := by
    rw [← List.replicate_add]; congr 1; omega
  have h1 := pointsToBytes_append (B + BitVec.ofNat 64 l.length) (List.replicate 64 0#8)
    (List.replicate (S - l.length - 64) 0#8)
  rw [List.length_replicate] at h1
  rw [pointsToBytes_append, e, h1]

theorem pp_reorder4 (CW0 CW8 J1 H48 H56 Tp Bm Ix Sb J2 Lut TT Ka Kb In Pd Rz rest : SepProp) :
    (CW0 ∗ CW8 ∗ J1 ∗ H48 ∗ H56 ∗ Tp ∗ Bm ∗ Ix ∗ Sb ∗ J2 ∗
        ((Lut ∗ TT) ∗ (Ka ∗ Kb) ∗ (In ∗ Pd ∗ Rz) ∗ rest)) =
      ((In ∗ Lut ∗ Ix ∗ Bm ∗ (CW0 ∗ CW8)) ∗ Kb) ∗
        (Ka ∗ Pd ∗ TT ∗ H48 ∗ H56 ∗ Tp ∗ Sb ∗ (J1 ∗ J2 ∗ Rz ∗ rest)) := by
  ac_rfl

set_option maxRecDepth 20000 in
/-- **The Stage 1 call and what follows it.** -/
theorem pp_stage1_seg (h1 : Stage1InExeStatement) (h2 : PipelineInExeStatement)
    (hTS : TapeSizeStatement) (hSE : StringsEndStatement) (inputs : ProcessInputs) (t : State)
    (n : Nat) (w : BitVec 64)
    (stk : List (BitVec 8)) (rest : SepProp)
    (hn : n < 2 ^ 31) (hlen : inputs.stdin.length = n) (hstk : stk.length = 4096)
    (hpc : t.pc = 0x400098#64) (hrun : t.status = .Running)
    (hx19 : t.readReg64 .x19 = ExeLabels.imageEnd) (hx20 : t.readReg64 .x20 = BitVec.ofNat 64 n)
    (hx21 : t.readReg64 .x21 = w) (hx28 : t.readReg64 .x28 = BitVec.ofNat 64 (n / 64))
    (hal : t.sp &&& 0xf#64 = 0#64) (htr : t.trace = [])
    (hw : w.toNat + workBytes n ≤ 2 ^ 40) :
    SepWP exeProgram exitSvc t
      ((w ↦ₛ List.replicate (workPages n) 0#8) ∗
        (tablesMem ∗ ((t.sp - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗
          (ExeLabels.imageEnd ↦ₛ
            (inputs.stdin ++ List.replicate (bufferSize n - n) 0#8)) ∗ rest))
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x400098#64) pp_decode_0x98
  have hf1 := pp_fetch (pc := 0x40009c#64) pp_decode_0x9c
  have hf2 := pp_fetch (pc := 0x4000a0#64) pp_decode_0xa0
  have hf3 := pp_fetch (pc := 0x4000a4#64) pp_decode_0xa4
  have hf4 := pp_fetch (pc := 0x4000a8#64) pp_decode_0xa8
  have hf5 := pp_fetch (pc := 0x4000ac#64) pp_decode_0xac
  have hf6 := pp_fetch (pc := 0x4000b0#64) pp_decode_0xb0
  have hf7 := pp_fetch (pc := 0x4000b4#64) pp_decode_0xb4
  have hf8 := pp_fetch (pc := 0x4000b8#64) pp_decode_0xb8
  have hf9 := pp_fetch (pc := 0x4000bc#64) pp_decode_0xbc
  have hf10 := pp_fetch (pc := 0x4000c0#64) pp_decode_0xc0
  have hf11 := pp_fetch (pc := 0x4000c4#64) pp_decode_0xc4
  have hf12 := pp_fetch (pc := 0x4000c8#64) pp_decode_0xc8
  have hf13 := pp_fetch (pc := 0x4000cc#64) pp_decode_0xcc
  have hb := pp_bufferSize_bounds n hn
  rw [pp_work_split]
  unfold WorkPieces
  generalize hsp : t.sp = sp0 at *
  sym_block 13
  rw [pp_addr24 w n hn, pp_addr25 w n hn, pp_addr26 w n hn]
  refine pp_step_bl (by simp) (by simp [hrun]) hf13 ?_
  obtain ⟨fr, hfr⟩ := pp_frame_of_bytes sp0 (stk.drop 3792) (by simp; omega)
  have hbuf := pp_buf_split ExeLabels.imageEnd inputs.stdin (bufferSize n) (by omega)
  rw [hlen] at hbuf
  have hK := fun (e : State) (he : Stage1.AtEntry ExeLabels.stage1 (pp_s1call inputs n w) e) =>
    h1 (pp_s1call inputs n w) e (fun _ => 0#32) (fun _ => 0#64) 0#64 fr
      (pp_s1call_wf inputs n w hn hlen) he
  unfold tablesMem
  rw [show (BitVec.ofNat 64 stackOwned : BitVec 64) = 4096#64 from rfl,
    pp_stk_split sp0 stk hstk, hfr, hbuf, pp_reorder4]
  have hcm : ∀ x : State, x.sp = sp0 →
      ((ExeLabels.imageEnd ↦ₛ inputs.stdin) ∗ stage1LutMem ExeLabels.lut ∗
          u32Buf (w + BitVec.ofNat 64 (oIdx n)) (n + 16) (fun _ => 0#32) ∗
          u64Buf (w + BitVec.ofNat 64 (oBm n)) (n / 64 + 2) (fun _ => 0#64) ∗
          ((w ↦₆₄ (w + BitVec.ofNat 64 (oBm n))) ∗ ((w + 8#64) ↦₆₄ 0#64))) ∗
        Stage1.StackFrame sp0 fr ⊢
      Stage1.CallerMemory (pp_s1call inputs n w) (fun _ => 0#32) (fun _ => 0#64) 0#64 ∗
        Stage1.StackFrame x.sp fr := by
    intro x hx
    rw [hx]
    unfold Stage1.CallerMemory extraMem SimdJson.Proofs.TailCopyAsm.bytesAt
    simp only [pp_s1call, pp_inputBytes_toByteArray]
    exact Entails.refl _
  refine pp_call (hK _ ?_) (sepConj_mono_left (hcm _ (by simp [hsp]))) ?_
  · refine ⟨by simp, by simp [hrun], by simp [hsp, hal], by simp [pp_s1call],
      by simp [pp_s1call, pp_toByteArray_size, hlen], by simp [pp_s1call],
      by simp [pp_s1call], by simp [pp_s1call]⟩
  · intro sf P₀ hpc' hrun' ⟨od', bd', fr', hent, hret, hidx, hbm, hregs, hpf⟩
    have hcs := hregs.calleeSaved
    simp only [SimdJson.Proofs.TailCopyAsm.calleeSavedPreserved,
      SimdJson.Proofs.TailCopyAsm.CalleeSaved.ofState] at hcs
    obtain ⟨c19, c20, c21, _, c23, _, c25, c26, _⟩ := hcs
    have hsf : sf.sp = sp0 := by rw [hregs.sp]; simp [hsp]
    have str0 : sf.trace = [] := by rw [hpf.2.1]; simp [htr]
    refine SepWP.weaken_pre (sepConj_mono_left hent) ?_
    rw [← hregs.sp, ← hsf]
    have hpc'' : sf.pc = 0x4000d0#64 := by rw [hpc']; simp
    exact pp_after_stage1 h2 hTS hSE inputs sf n w od' bd' fr' (stk.take 3792)
      (by simp; omega) _ hn hlen hpc'' hrun' hret hidx hbm
      (by rw [c19]; simp [hx19]) (by rw [c20]; simp [hx20]) (by rw [c21]; simp [hx21]) (by rw [c23]; simp)
      (by rw [c25]; simp) (by rw [c26]; simp) (by rw [hsf]; exact hal) str0 hw

end SimdJson.Exe.ParsePhase
