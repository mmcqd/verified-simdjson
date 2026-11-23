import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Generated.Stage1Code
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Prog

namespace SimdJson.Proofs.TailCopyAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x0 → 0x60, 0x3cc → 0x464]

/-! ## Byte-array vocabulary -/

/-- Contiguous byte array `bs` at `addr` (ProofLib's `↦ₛ`, i.e. one `↦₈` cell per byte). -/
abbrev bytesAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp := addr ↦ₛ bs

theorem bytesAt_focus (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (h : i < bs.length) :
    bytesAt p bs =
      (bytesAt p (bs.take i) ∗ ((p + BitVec.ofNat 64 i) ↦₈ bs.getD i 0#8) ∗
        bytesAt (p + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) := by
  have e : bs = bs.take i ++ (bs.getD i 0#8 :: bs.drop (i + 1)) := by
    rw [← List.drop_eq_getD_cons bs i 0#8 h, List.take_append_drop]
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, List.length_take_of_le (Nat.le_of_lt h), pointsToBytes_cons_off]

theorem bytesAt_set (p : BitVec 64) (bs : List (BitVec 8)) (i : Nat) (v : BitVec 8)
    (h : i < bs.length) :
    (bytesAt p (bs.take i) ∗ ((p + BitVec.ofNat 64 i) ↦₈ v) ∗
        bytesAt (p + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))) = bytesAt p (bs.set i v) := by
  unfold bytesAt
  rw [List.set_eq_take_cons_drop bs i v h, pointsToBytes_append,
    List.length_take_of_le (Nat.le_of_lt h), pointsToBytes_cons_off]

theorem copy_set_step (tail old : List (BitVec 8)) (i : Nat)
    (h1 : i < tail.length) (h2 : i < old.length) :
    (tail.take i ++ old.drop i).set i (tail.getD i 0#8) =
      tail.take (i + 1) ++ old.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt h1), Nat.sub_self]
  rw [List.drop_eq_getD_cons old i 0#8 h2, List.set_cons_zero,
    List.take_succ_eq_take_append_getD tail i 0#8 h1, List.append_assoc]
  rfl

/-! ## 16-byte chunks as little-endian `BitVec 128` -/

/-- Little-endian packing of 16 bytes into a `BitVec 128` (byte 0 is least significant);
    `0` on lists of any other length. -/
def pack128 : List (BitVec 8) → BitVec 128
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 : BitVec 64) ++
      (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64)
  | _ => 0#128

/-- The 64-byte tail block: `tail` followed by ASCII-space (`0x20`) padding. -/
def padBlock (tail : List (BitVec 8)) : List (BitVec 8) :=
  tail ++ List.replicate (64 - tail.length) 0x20#8

/-- 128-bit little-endian word `k` (`k = 0..3`) of a 64-byte block. -/
def blockChunk (bs : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  pack128 ((bs.drop (16 * k)).take 16)

theorem padBlock_length (tail : List (BitVec 8)) (h : tail.length ≤ 64) :
    (padBlock tail).length = 64 := by
  simp [padBlock]; omega

theorem bytesAt_16_eq (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesAt p bs = (p ↦₁₂₈ pack128 bs) := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    unfold bytesAt
    conv =>
      lhs
      rw [show ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] :
          List (BitVec 8)) = [b0, b1, b2, b3, b4, b5, b6, b7] ++
            [b8, b9, b10, b11, b12, b13, b14, b15] from rfl,
        pointsToBytes_append, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
    exact pointsTo64_pair p _ _

theorem bytesAt_64_eq (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 64) :
    bytesAt p bs =
      ((p ↦₁₂₈ blockChunk bs 0) ∗ ((p + 16#64) ↦₁₂₈ blockChunk bs 1) ∗
        ((p + 32#64) ↦₁₂₈ blockChunk bs 2) ∗ ((p + 48#64) ↦₁₂₈ blockChunk bs 3)) := by
  have e : bs = (bs.drop (16 * 0)).take 16 ++ ((bs.drop (16 * 1)).take 16 ++
      ((bs.drop (16 * 2)).take 16 ++ (bs.drop (16 * 3)).take 16)) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_append, List.length_take, List.length_drop, List.getElem_take,
        List.getElem_drop]
      repeat' split
      all_goals first | (congr 1; omega) | omega
  have l : ∀ k, k ≤ 3 → ((bs.drop (16 * k)).take 16).length = 16 := by
    intro k hk; simp; omega
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append, l 0 (by omega),
    l 1 (by omega), l 2 (by omega)]
  have a2 : p + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = p + 32#64 := by bv_omega
  have a3 : p + 32#64 + BitVec.ofNat 64 16 = p + 48#64 := by bv_omega
  rw [a2, a3]
  change (bytesAt p _ ∗ bytesAt (p + 16#64) _ ∗ bytesAt (p + 32#64) _ ∗ bytesAt (p + 48#64) _) = _
  rw [bytesAt_16_eq _ _ (l 0 (by omega)), bytesAt_16_eq _ _ (l 1 (by omega)),
    bytesAt_16_eq _ _ (l 2 (by omega)), bytesAt_16_eq _ _ (l 3 (by omega))]
  rfl

/-! ## Register-frame vocabulary -/

/-- `x18` (platform register) and the AAPCS64 callee-saved GPRs `x19..x30`. -/
def keptGprs : List Reg :=
  [.x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- `v8..v31`: every SIMD register the tail path must not disturb. -/
def keptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5,
   24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- GPRs untouched by `.Ltail_copy` that later code relies on: `x1`, `x2`, `x18..x30`. -/
def loopKeptGprs : List Reg :=
  [.x1, .x2, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- GPRs preserved by the whole tail path: `x2` (output cursor), `x18`, and `x19..x30`
    except `x26` (which the tail path zeroes). -/
def tailKeptGprs : List Reg :=
  [.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28, .x29, .x30]

/-- Frame of `.Ltail_copy`: `sp`, `x1`, `x2`, `x18..x30` and *all* SIMD registers are
    unchanged. -/
def TailCopyFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq loopKeptGprs s sf ∧ ∀ i, sf.readVReg128 i = s.readVReg128 i

/-- Frame of the tail path: `sp`, `tailKeptGprs` and `v8..v31` are unchanged. -/
def TailFrame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq tailKeptGprs s sf ∧ VregsEq keptVregs s sf

theorem TailFrame.trans {s t u : State} (h1 : TailFrame s t) (h2 : TailFrame t u) :
    TailFrame s u :=
  ⟨h2.1.trans h1.1, fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun i hi => (h2.2.2 i hi).trans (h1.2.2 i hi)⟩

theorem TailCopyFrame.refl (s : State) : TailCopyFrame s s :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem TailCopyFrame.trans {s t u : State} (h1 : TailCopyFrame s t) (h2 : TailCopyFrame t u) :
    TailCopyFrame s u :=
  ⟨h2.1.trans h1.1, fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun i => (h2.2.2 i).trans (h1.2.2 i)⟩

theorem TailCopyFrame.toTailFrame {s t : State} (h : TailCopyFrame s t) : TailFrame s t := by
  refine ⟨h.1, fun r hr => h.2.1 r ?_, fun i _ => h.2.2 i⟩
  revert r
  simp [tailKeptGprs, loopKeptGprs]

/-! ## `.Ltail_copy` -/

/-- One `.Ltail_copy` iteration that branches back to the loop head (`x4 ≠ 1`). -/
theorem tail_copy_iter_back (base : BitVec 64) (st : State) (src dst n : BitVec 64) (i : Nat)
    (tail cur : List (BitVec 8)) (hi : i < tail.length) (hi' : i < cur.length)
    (hpc : st.pc = base + Stage1Labels.tail_copy) (hrun : st.status = .Running)
    (hx0 : st.readReg64 .x0 = src + BitVec.ofNat 64 i)
    (hx3 : st.readReg64 .x3 = dst + BitVec.ofNat 64 i)
    (hx4 : st.readReg64 .x4 = n) (hn : n ≠ 1#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_copy) st
      (bytesAt src tail ∗ bytesAt dst cur)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x4 = n - 1#64 ∧ TailCopyFrame st sf)
        (bytesAt src tail ∗ bytesAt dst (cur.set i (tail.getD i 0#8)))) := by
  change st.pc = base + 0x3e4#64 at hpc
  show SepWP _ (base + 0x3e4#64) _ _ _
  have hf0 := stage1_fetch base stage1_decode_0x3e4
  have hf1 := stage1_fetch base stage1_decode_0x3e8
  have hf2 := stage1_fetch base stage1_decode_0x3ec
  have hf3 := stage1_fetch base stage1_decode_0x3f0
  generalize stage1WordsProgram base = prog at *
  simp only [TailCopyFrame, GprsEq, loopKeptGprs, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  rw [bytesAt_focus src tail i hi, bytesAt_focus dst cur i hi']
  sym_block
  rw [← bytesAt_set dst cur i _ hi']
  wp_done

/-- The last `.Ltail_copy` iteration (`x4 = 1`), falling through to `base + Stage1Labels.tail_copy_done`. -/
theorem tail_copy_iter_exit (base : BitVec 64) (st : State) (src dst : BitVec 64) (i : Nat)
    (tail cur : List (BitVec 8)) (hi : i < tail.length) (hi' : i < cur.length)
    (hpc : st.pc = base + Stage1Labels.tail_copy) (hrun : st.status = .Running)
    (hx0 : st.readReg64 .x0 = src + BitVec.ofNat 64 i)
    (hx3 : st.readReg64 .x3 = dst + BitVec.ofNat 64 i)
    (hx4 : st.readReg64 .x4 = 1#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_copy_done) st
      (bytesAt src tail ∗ bytesAt dst cur)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 (i + 1) ∧
          sf.readReg64 .x4 = 0#64 ∧ TailCopyFrame st sf)
        (bytesAt src tail ∗ bytesAt dst (cur.set i (tail.getD i 0#8)))) := by
  change st.pc = base + 0x3e4#64 at hpc
  show SepWP _ (base + 0x3f4#64) _ _ _
  have hf0 := stage1_fetch base stage1_decode_0x3e4
  have hf1 := stage1_fetch base stage1_decode_0x3e8
  have hf2 := stage1_fetch base stage1_decode_0x3ec
  have hf3 := stage1_fetch base stage1_decode_0x3f0
  generalize stage1WordsProgram base = prog at *
  simp only [TailCopyFrame, GprsEq, loopKeptGprs, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  rw [bytesAt_focus src tail i hi, bytesAt_focus dst cur i hi']
  sym_block
  rw [← bytesAt_set dst cur i _ hi']
  wp_done

/-- Pure loop invariant of `.Ltail_copy` with `m + 1` iterations still to run. -/
def TailCopyInv (s : State) (src dst : BitVec 64) (rem : Nat) (m : Nat) (st : State) : Prop :=
  m + 1 ≤ rem ∧
  st.readReg64 .x0 = src + BitVec.ofNat 64 (rem - (m + 1)) ∧
  st.readReg64 .x3 = dst + BitVec.ofNat 64 (rem - (m + 1)) ∧
  st.readReg64 .x4 = BitVec.ofNat 64 (m + 1) ∧
  TailCopyFrame s st

/-- **`.Ltail_copy`** (`base + Stage1Labels.tail_copy` → `base + Stage1Labels.tail_copy_done`):
    `ldrb w5, [x0], #1; strb w5, [x3], #1; subs x4, x4, #1; b.ne .Ltail_copy`.

    Copies the `rem` bytes `tail` at `src` over the first `rem` bytes of the array `old` at `dst`,
    leaving `old.drop rem` (the bytes at `[dst + rem, dst + old.length)`) untouched. -/
theorem stage1_tail_copy_loop_spec (base : BitVec 64) (s : State) (src dst : BitVec 64)
    (rem : Nat) (tail old : List (BitVec 8))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem) (hold : rem ≤ old.length)
    (hpc : s.pc = base + Stage1Labels.tail_copy) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hx3 : s.readReg64 .x3 = dst)
    (hx4 : s.readReg64 .x4 = BitVec.ofNat 64 rem) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_copy_done) s
      (bytesAt src tail ∗ bytesAt dst old)
      (sepPost (fun sf => sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧
          sf.readReg64 .x3 = dst + BitVec.ofNat 64 rem ∧
          sf.readReg64 .x4 = 0#64 ∧ TailCopyFrame s sf)
        (bytesAt src tail ∗ bytesAt dst (tail ++ old.drop rem))) := by
  refine SepWP.loop_measure_sep (head_pc := base + 0x3e4#64) (m := rem - 1)
    (fun m _ => bytesAt src tail ∗
      bytesAt dst (tail.take (rem - (m + 1)) ++ old.drop (rem - (m + 1))))
    (TailCopyInv s src dst rem) hpc hrun ?_ ?_ ?_ ?_
  · -- initial spatial entailment
    have e : rem - (rem - 1 + 1) = 0 := by omega
    simp only [e, List.take_zero, List.drop_zero, List.nil_append]
    exact Entails.refl _
  · -- initial pure invariant
    have e : rem - (rem - 1 + 1) = 0 := by omega
    have e' : rem - 1 + 1 = rem := by omega
    refine ⟨by omega, ?_, ?_, ?_, TailCopyFrame.refl s⟩
    · rw [e, hx0]; simp
    · rw [e, hx3]; simp
    · rw [e', hx4]
  · -- last iteration: fall through to `base + Stage1Labels.tail_copy_done`
    intro st hpc' hrun' ⟨hm, h0, h3, h4, hfr⟩
    have e : rem - (0 + 1) + 1 = rem := by omega
    refine SepWP.mono (tail_copy_iter_exit base st src dst (rem - (0 + 1)) tail _
      (by omega) (by simp; omega) hpc' hrun' h0 h3 h4) ?_
    intro sf Pf _ _ ⟨⟨g0, g3, g4, gfr⟩, hent⟩
    rw [e] at g0 g3
    refine ⟨⟨g0, g3, g4, hfr.trans gfr⟩, ?_⟩
    rw [copy_set_step tail old _ (by omega) (by omega), e,
      List.take_of_length_le (Nat.le_of_eq htail)] at hent
    exact hent
  · -- any earlier iteration: branch back to the head
    intro m st hpc' hrun' ⟨hm, h0, h3, h4, hfr⟩
    right
    have e : rem - (m + 1 + 1) + 1 = rem - (m + 1) := by omega
    have hne : BitVec.ofNat 64 (m + 1 + 1) ≠ 1#64 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    refine SepWP.mono (tail_copy_iter_back base st src dst _ (rem - (m + 1 + 1)) tail _
      (by omega) (by simp; omega) hpc' hrun' h0 h3 h4 hne) ?_
    intro sf Pf _ _ ⟨⟨g0, g3, g4, gfr⟩, hent⟩
    rw [e] at g0 g3
    refine ⟨⟨by omega, g0, g3, ?_, hfr.trans gfr⟩, ?_⟩
    · rw [g4]; bv_omega
    · rw [copy_set_step tail old _ (by omega) (by omega), e] at hent
      exact hent

/-! ## `.Ltail_check` -/

/-- Sixteen ASCII spaces: the value `movi v0.16b, #0x20` leaves in `v0`. -/
def spaces128 : BitVec 128 := 0x20202020202020202020202020202020#128

theorem blockChunk_spaces_0 : blockChunk (List.replicate 64 0x20#8) 0 = spaces128 := by decide
theorem blockChunk_spaces_1 : blockChunk (List.replicate 64 0x20#8) 1 = spaces128 := by decide
theorem blockChunk_spaces_2 : blockChunk (List.replicate 64 0x20#8) 2 = spaces128 := by decide
theorem blockChunk_spaces_3 : blockChunk (List.replicate 64 0x20#8) 3 = spaces128 := by decide

theorem bytesAt_spaces (p : BitVec 64) :
    bytesAt p (List.replicate 64 0x20#8) =
      ((p ↦₁₂₈ spaces128) ∗ ((p + 16#64) ↦₁₂₈ spaces128) ∗
        ((p + 32#64) ↦₁₂₈ spaces128) ∗ ((p + 48#64) ↦₁₂₈ spaces128)) := by
  rw [bytesAt_64_eq p _ List.length_replicate, blockChunk_spaces_0, blockChunk_spaces_1,
    blockChunk_spaces_2, blockChunk_spaces_3]

/-- `.Ltail_check` with `x26 ≠ 0`, up to the head of `.Ltail_copy`: fill `[sp, sp + 64)` with
    spaces, `x3 := sp`, `x4 := x26`. -/
theorem tail_setup (base : BitVec 64) (s : State) (src spv n : BitVec 64)
    (tail : List (BitVec 8)) (c0 c1 c2 c3 : BitVec 128)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src)
    (hx26 : s.readReg64 .x26 = n) (hn : n ≠ 0#64)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_copy) s
      (bytesAt src tail ∗ (spv ↦₁₂₈ c0) ∗ ((spv + 16#64) ↦₁₂₈ c1) ∗ ((spv + 32#64) ↦₁₂₈ c2) ∗
        ((spv + 48#64) ↦₁₂₈ c3))
      (sepPost (fun sf => sf.readReg64 .x0 = src ∧ sf.readReg64 .x3 = spv ∧
          sf.readReg64 .x4 = n ∧ TailFrame s sf)
        (bytesAt src tail ∗ (spv ↦₁₂₈ spaces128) ∗ ((spv + 16#64) ↦₁₂₈ spaces128) ∗
          ((spv + 32#64) ↦₁₂₈ spaces128) ∗ ((spv + 48#64) ↦₁₂₈ spaces128))) := by
  change s.pc = base + 0x3cc#64 at hpc
  show SepWP _ (base + 0x3e4#64) _ _ _
  have hf0 := stage1_fetch base stage1_decode_0x3cc
  have hf1 := stage1_fetch base stage1_decode_0x3d0
  have hf2 := stage1_fetch base stage1_decode_0x3d4
  have hf3 := stage1_fetch base stage1_decode_0x3d8
  have hf4 := stage1_fetch base stage1_decode_0x3dc
  have hf5 := stage1_fetch base stage1_decode_0x3e0
  generalize stage1WordsProgram base = prog at *
  simp only [TailFrame, GprsEq, VregsEq, tailKeptGprs, keptVregs, spaces128,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_step
  sym_block
  wp_done

/-- After `.Ltail_copy`: `mov x26, #0; mov x1, #0; ldp q0, q1, [sp]; ldp q2, q3, [sp, #32];
    b .Lprocess_block`. -/
theorem tail_reload (base : BitVec 64) (st : State) (src spv : BitVec 64)
    (tail : List (BitVec 8)) (c0 c1 c2 c3 : BitVec 128)
    (hpc : st.pc = base + Stage1Labels.tail_copy_done) (hrun : st.status = .Running)
    (hsp : st.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_block) st
      (bytesAt src tail ∗ (spv ↦₁₂₈ c0) ∗ ((spv + 16#64) ↦₁₂₈ c1) ∗ ((spv + 32#64) ↦₁₂₈ c2) ∗
        ((spv + 48#64) ↦₁₂₈ c3))
      (sepPost (fun sf => sf.readVReg128 0#5 = c0 ∧ sf.readVReg128 1#5 = c1 ∧
          sf.readVReg128 2#5 = c2 ∧ sf.readVReg128 3#5 = c3 ∧
          sf.readReg64 .x26 = 0#64 ∧ sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = st.readReg64 .x0 ∧ TailFrame st sf)
        (bytesAt src tail ∗ (spv ↦₁₂₈ c0) ∗ ((spv + 16#64) ↦₁₂₈ c1) ∗
          ((spv + 32#64) ↦₁₂₈ c2) ∗ ((spv + 48#64) ↦₁₂₈ c3))) := by
  change st.pc = base + 0x3f4#64 at hpc
  show SepWP _ (base + 0x158#64) _ _ _
  have hf0 := stage1_fetch base stage1_decode_0x3f4
  have hf1 := stage1_fetch base stage1_decode_0x3f8
  have hf2 := stage1_fetch base stage1_decode_0x3fc
  have hf3 := stage1_fetch base stage1_decode_0x400
  have hf4 := stage1_fetch base stage1_decode_0x404
  generalize stage1WordsProgram base = prog at *
  simp only [TailFrame, GprsEq, VregsEq, tailKeptGprs, keptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- **`.Ltail_check`, tail path** (`base + Stage1Labels.tail_check` → `base + Stage1Labels.process_block`, `1 ≤ rem ≤ 63`):
    copies the `rem` tail bytes into the scratch block `[sp, sp + 64)`, pads with `0x20`, and
    enters `.Lprocess_block` with `q0..q3` holding that block, `x26 = 0`, `x1 = 0`. -/
theorem stage1_tail_check_tail_spec (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8))
    (hrem1 : 1 ≤ rem) (hrem : rem ≤ 63) (htail : tail.length = rem)
    (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 rem)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.process_block) s
      (bytesAt src tail ∗ bytesAt spv scratch)
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
          sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
          sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
          sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
          sf.readReg64 .x26 = 0#64 ∧ sf.readReg64 .x1 = 0#64 ∧
          sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧ TailFrame s sf)
        (bytesAt src tail ∗ bytesAt spv (padBlock tail))) := by
  have hne : BitVec.ofNat 64 rem ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hpl : (padBlock tail).length = 64 := padBlock_length tail (by omega)
  have epad : tail ++ (List.replicate 64 0x20#8).drop rem = padBlock tail := by
    simp only [padBlock, htail, List.drop_replicate]
  rw [bytesAt_64_eq spv scratch hscr, bytesAt_64_eq spv (padBlock tail) hpl]
  refine SepWP.seq (tail_setup base s src spv _ tail _ _ _ _ hpc hrun hx0 hx26 hne hsp halign) ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, m3, m4, mfr⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  rw [← bytesAt_spaces spv]
  refine SepWP.seq (stage1_tail_copy_loop_spec base sm src spv rem tail _ hrem1 hrem htail
    (by simp; omega) hpcm hrunm m0 m3 m4) ?_
  intro sl Pl hpcl hrunl ⟨⟨l0, l3, l4, lfr⟩, hentl⟩
  refine SepWP.weaken_pre hentl ?_
  rw [epad, bytesAt_64_eq spv (padBlock tail) hpl]
  refine SepWP.mono (tail_reload base sl src spv tail _ _ _ _ hpcl hrunl
    (lfr.1.trans (mfr.1.trans hsp)) halign) ?_
  intro sf Pf _ _ ⟨⟨f0, f1, f2, f3, f26, f1', fx0, ffr⟩, hentf⟩
  exact ⟨⟨f0, f1, f2, f3, f26, f1', fx0.trans l0,
    (mfr.trans lfr.toTailFrame).trans ffr⟩, hentf⟩

/-- **`.Ltail_check`, no tail** (`base + Stage1Labels.tail_check` → `base + Stage1Labels.finish`, `x26 = 0`): `cbz x26, .Lfinish`
    goes straight to `.Lfinish`. It owns no memory (`emp`), so by the frame property of `SepWP`
    neither `[sp, sp + 64)` nor `buf` is touched, and no register changes. -/
theorem stage1_tail_check_finish_spec (base : BitVec 64) (s : State)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx26 : s.readReg64 .x26 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.finish) s emp
      (sepPost (fun sf => sf.sp = s.sp ∧ (∀ r, sf.readReg64 r = s.readReg64 r) ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i) ∧ sf.pstate = s.pstate) emp) := by
  change s.pc = base + 0x3cc#64 at hpc
  show SepWP _ (base + 0x408#64) _ _ _
  have hf0 := stage1_fetch base stage1_decode_0x3cc
  generalize stage1WordsProgram base = prog at *
  sym_block
  wp_done

/-- **`.Ltail_check`** (`base + Stage1Labels.tail_check`): both exits. With `x26 = 0` control reaches `.Lfinish`
    (`base + Stage1Labels.finish`) with nothing changed; with `1 ≤ x26 ≤ 63` it reaches `.Lprocess_block`
    (`base + Stage1Labels.process_block`) with the space-padded tail block in `q0..q3`. -/
theorem stage1_tail_check_spec (base : BitVec 64) (s : State) (src spv : BitVec 64)
    (rem : Nat) (tail scratch : List (BitVec 8))
    (hrem : rem ≤ 63) (htail : tail.length = rem) (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = src) (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 rem)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    (rem = 0 →
      SepWP (stage1WordsProgram base) (base + Stage1Labels.finish) s emp
        (sepPost (fun sf => sf.sp = s.sp ∧ (∀ r, sf.readReg64 r = s.readReg64 r) ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i) ∧ sf.pstate = s.pstate) emp)) ∧
    (1 ≤ rem →
      SepWP (stage1WordsProgram base) (base + Stage1Labels.process_block) s
        (bytesAt src tail ∗ bytesAt spv scratch)
        (sepPost (fun sf =>
            sf.readVReg128 0#5 = blockChunk (padBlock tail) 0 ∧
            sf.readVReg128 1#5 = blockChunk (padBlock tail) 1 ∧
            sf.readVReg128 2#5 = blockChunk (padBlock tail) 2 ∧
            sf.readVReg128 3#5 = blockChunk (padBlock tail) 3 ∧
            sf.readReg64 .x26 = 0#64 ∧ sf.readReg64 .x1 = 0#64 ∧
            sf.readReg64 .x0 = src + BitVec.ofNat 64 rem ∧ TailFrame s sf)
          (bytesAt src tail ∗ bytesAt spv (padBlock tail)))) :=
  ⟨fun h0 => stage1_tail_check_finish_spec base s hpc hrun (by rw [hx26, h0]),
   fun h1 => stage1_tail_check_tail_spec base s src spv rem tail scratch h1 hrem htail hscr
     hpc hrun hx0 hx26 hsp halign⟩

/-! ## Callee-saved frame -/

/-- Values of the callee-saved registers `x19..x30` and `d8..d15` (low halves of `v8..v15`). -/
structure CalleeSaved where
  x19 : BitVec 64
  x20 : BitVec 64
  x21 : BitVec 64
  x22 : BitVec 64
  x23 : BitVec 64
  x24 : BitVec 64
  x25 : BitVec 64
  x26 : BitVec 64
  x27 : BitVec 64
  x28 : BitVec 64
  x29 : BitVec 64
  x30 : BitVec 64
  d8 : BitVec 64
  d9 : BitVec 64
  d10 : BitVec 64
  d11 : BitVec 64
  d12 : BitVec 64
  d13 : BitVec 64
  d14 : BitVec 64
  d15 : BitVec 64

/-- The callee-saved register values of state `s`. -/
def CalleeSaved.ofState (s : State) : CalleeSaved where
  x19 := s.readReg64 .x19
  x20 := s.readReg64 .x20
  x21 := s.readReg64 .x21
  x22 := s.readReg64 .x22
  x23 := s.readReg64 .x23
  x24 := s.readReg64 .x24
  x25 := s.readReg64 .x25
  x26 := s.readReg64 .x26
  x27 := s.readReg64 .x27
  x28 := s.readReg64 .x28
  x29 := s.readReg64 .x29
  x30 := s.readReg64 .x30
  d8 := s.readVReg64 8#5
  d9 := s.readVReg64 9#5
  d10 := s.readVReg64 10#5
  d11 := s.readVReg64 11#5
  d12 := s.readVReg64 12#5
  d13 := s.readVReg64 13#5
  d14 := s.readVReg64 14#5
  d15 := s.readVReg64 15#5

/-- The 20 save slots `[spv + 64, spv + 224)` of the 224-byte frame whose base (the callee's
    `sp`) is `spv`, laid out exactly as the prologue's `stp`s write them. -/
def frameSlots (spv : BitVec 64) (c : CalleeSaved) : SepProp :=
  ((spv + 64#64) ↦₆₄ c.x19) ∗ ((spv + 72#64) ↦₆₄ c.x20) ∗
  ((spv + 80#64) ↦₆₄ c.x21) ∗ ((spv + 88#64) ↦₆₄ c.x22) ∗
  ((spv + 96#64) ↦₆₄ c.x23) ∗ ((spv + 104#64) ↦₆₄ c.x24) ∗
  ((spv + 112#64) ↦₆₄ c.x25) ∗ ((spv + 120#64) ↦₆₄ c.x26) ∗
  ((spv + 128#64) ↦₆₄ c.d8) ∗ ((spv + 136#64) ↦₆₄ c.d9) ∗
  ((spv + 144#64) ↦₆₄ c.d10) ∗ ((spv + 152#64) ↦₆₄ c.d11) ∗
  ((spv + 160#64) ↦₆₄ c.d12) ∗ ((spv + 168#64) ↦₆₄ c.d13) ∗
  ((spv + 176#64) ↦₆₄ c.d14) ∗ ((spv + 184#64) ↦₆₄ c.d15) ∗
  ((spv + 192#64) ↦₆₄ c.x27) ∗ ((spv + 200#64) ↦₆₄ c.x28) ∗
  ((spv + 208#64) ↦₆₄ c.x29) ∗ ((spv + 216#64) ↦₆₄ c.x30)

/-! ## Prologue -/

/-- **Prologue** (`base + Stage1Labels.simdjson_stage1_lut` → `base + Stage1Labels.setup_consts`): `sub sp, sp, #224`, the ten callee-save `stp`s
    (`x19..x30`, `d8..d15`) into `[sp + 64, sp + 224)`, and the scalar loop set-up
    (LUT pointers, `out` base, carries, SWAR constants, `tail_rem`, `end_ptr`).

    `spi` is the caller's (16-byte aligned) `sp`; the frame is `[spi - 224, spi)`, split into the
    64-byte tail scratch block `[spi - 224, spi - 160)` and the 20 save slots. -/
theorem stage1_prologue_save_spec (base : BitVec 64) (s : State)
    (spi buf len out lut : BitVec 64) (scratch : List (BitVec 8)) (old : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = len)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.setup_consts) s
      (bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) old)
      (sepPost (fun sf =>
          sf.sp = spi - 224#64 ∧
          sf.readReg64 .x0 = buf ∧
          sf.readReg64 .x1 = buf + (len &&& ~~~63#64) ∧
          sf.readReg64 .x2 = out ∧
          sf.readReg64 .x3 = lut ∧
          sf.readReg64 .x4 = len &&& ~~~63#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          sf.readReg64 .x19 = out ∧
          sf.readReg64 .x20 = lut + 12288#64 ∧
          sf.readReg64 .x21 = 0#64 ∧
          sf.readReg64 .x22 = 0#64 ∧
          sf.readReg64 .x23 = 0#64 ∧
          sf.readReg64 .x24 = 0#64 ∧
          sf.readReg64 .x25 = 0x0303030303030303#64 ∧
          sf.readReg64 .x26 = len &&& 63#64 ∧
          sf.readReg64 .x27 = lut + 4096#64 ∧
          sf.readReg64 .x28 = lut ∧
          sf.readReg64 .x29 = 0x0101010101010101#64 ∧
          sf.readReg64 .x30 = lut + 8192#64 ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i))
        (bytesAt (spi - 224#64) scratch ∗
          frameSlots (spi - 224#64) (CalleeSaved.ofState s))) := by
  change s.pc = base + 0x0#64 at hpc
  show SepWP _ (base + 0x64#64) _ _ _
  have hf00 := stage1_fetch base stage1_decode_0x0
  have hf04 := stage1_fetch base stage1_decode_0x4
  have hf08 := stage1_fetch base stage1_decode_0x8
  have hf0c := stage1_fetch base stage1_decode_0xc
  have hf10 := stage1_fetch base stage1_decode_0x10
  have hf14 := stage1_fetch base stage1_decode_0x14
  have hf18 := stage1_fetch base stage1_decode_0x18
  have hf1c := stage1_fetch base stage1_decode_0x1c
  have hf20 := stage1_fetch base stage1_decode_0x20
  have hf24 := stage1_fetch base stage1_decode_0x24
  have hf28 := stage1_fetch base stage1_decode_0x28
  have hf2c := stage1_fetch base stage1_decode_0x2c
  have hf30 := stage1_fetch base stage1_decode_0x30
  have hf34 := stage1_fetch base stage1_decode_0x34
  have hf38 := stage1_fetch base stage1_decode_0x38
  have hf3c := stage1_fetch base stage1_decode_0x3c
  have hf40 := stage1_fetch base stage1_decode_0x40
  have hf44 := stage1_fetch base stage1_decode_0x44
  have hf48 := stage1_fetch base stage1_decode_0x48
  have hf4c := stage1_fetch base stage1_decode_0x4c
  have hf50 := stage1_fetch base stage1_decode_0x50
  have hf54 := stage1_fetch base stage1_decode_0x54
  have hf58 := stage1_fetch base stage1_decode_0x58
  have hf5c := stage1_fetch base stage1_decode_0x5c
  have hf60 := stage1_fetch base stage1_decode_0x60
  generalize stage1WordsProgram base = prog at *
  simp only [frameSlots, CalleeSaved.ofState, State.readVReg64]
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-! ## `.Lfinish` / `.Lepilogue` -/

/-- Return value of `_simdjson_stage1_lut` as computed by `.Lfinish`:
    `-2` on a UTF-8 error (`v12 ≠ 0 ∨ x24 ≠ 0`), else `-1` inside an unclosed string
    (`x22 ≠ 0`), else the number of indices written, `(x2 - x19) >>> 2`. -/
def stage1Result (v12 : BitVec 128) (x24 x22 x2 x19 : BitVec 64) : BitVec 64 :=
  if v12 ≠ 0#128 ∨ x24 ≠ 0#64 then BitVec.ofInt 64 (-2)
  else if x22 ≠ 0#64 then BitVec.ofInt 64 (-1)
  else (x2 - x19) >>> 2

theorem stage1Result_utf8_err {v12 : BitVec 128} {x24 : BitVec 64} (x22 x2 x19 : BitVec 64)
    (h : v12 ≠ 0#128 ∨ x24 ≠ 0#64) :
    stage1Result v12 x24 x22 x2 x19 = BitVec.ofInt 64 (-2) := by
  simp [stage1Result, h]

theorem stage1Result_unclosed {v12 : BitVec 128} {x24 x22 : BitVec 64} (x2 x19 : BitVec 64)
    (hv : v12 = 0#128) (h24 : x24 = 0#64) (h22 : x22 ≠ 0#64) :
    stage1Result v12 x24 x22 x2 x19 = BitVec.ofInt 64 (-1) := by
  simp [stage1Result, hv, h24, h22]

theorem stage1Result_count {v12 : BitVec 128} {x24 x22 : BitVec 64} (x2 x19 : BitVec 64)
    (hv : v12 = 0#128) (h24 : x24 = 0#64) (h22 : x22 = 0#64) :
    stage1Result v12 x24 x22 x2 x19 = (x2 - x19) >>> 2 := by
  simp [stage1Result, hv, h24, h22]

/-- `fmov x9, d12; umov x10, v12.d[1]; orr x9, x9, x10; orr x9, x9, x24` is zero iff
    `v12 = 0 ∧ x24 = 0`. -/
theorem finish_test_eq_zero_iff (v12 : BitVec 128) (x24 : BitVec 64) :
    (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) = 0#64 ↔
      (v12 = 0#128 ∧ x24 = 0#64) := by
  constructor
  · intro h; constructor <;> bv_bits
  · rintro ⟨rfl, rfl⟩; decide

/-- `.Lfinish` / `.Lret_unclosed` / `.Lret_utf8_err` up to `.Lepilogue` (`base + Stage1Labels.epilogue`):
    computes the return value in `x0`; owns no memory (`F` is an arbitrary frame). -/
theorem finish_front (base : BitVec 64) (s : State) (F : SepProp)
    (v12 : BitVec 128) (x24 x22 x2 x19 : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.finish) (hrun : s.status = .Running)
    (hv12 : s.readVReg128 12#5 = v12) (h24 : s.readReg64 .x24 = x24)
    (h22 : s.readReg64 .x22 = x22) (h2 : s.readReg64 .x2 = x2) (h19 : s.readReg64 .x19 = x19) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.epilogue) s F
      (sepPost (fun sf => sf.readReg64 .x0 = stage1Result v12 x24 x22 x2 x19 ∧
          sf.sp = s.sp ∧ sf.readReg64 .x18 = s.readReg64 .x18) F) := by
  change s.pc = base + 0x408#64 at hpc
  show SepWP _ (base + 0x428#64) _ _ _
  have hf408 := stage1_fetch base stage1_decode_0x408
  have hf40c := stage1_fetch base stage1_decode_0x40c
  have hf410 := stage1_fetch base stage1_decode_0x410
  have hf414 := stage1_fetch base stage1_decode_0x414
  have hf418 := stage1_fetch base stage1_decode_0x418
  have hf41c := stage1_fetch base stage1_decode_0x41c
  have hf420 := stage1_fetch base stage1_decode_0x420
  have hf424 := stage1_fetch base stage1_decode_0x424
  have hf458 := stage1_fetch base stage1_decode_0x458
  have hf45c := stage1_fetch base stage1_decode_0x45c
  have hf460 := stage1_fetch base stage1_decode_0x460
  have hf464 := stage1_fetch base stage1_decode_0x464
  generalize stage1WordsProgram base = prog at *
  have em2 : BitVec.ofInt 64 (-2) = 18446744073709551614#64 := by decide
  have em1 : BitVec.ofInt 64 (-1) = 18446744073709551615#64 := by decide
  by_cases hbad : v12 ≠ 0#128 ∨ x24 ≠ 0#64
  · have he : (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) ≠ 0#64 := by
      intro h
      have := (finish_test_eq_zero_iff v12 x24).mp h
      rcases hbad with hb | hb
      · exact hb this.1
      · exact hb this.2
    rw [stage1Result_utf8_err x22 x2 x19 hbad, em2]
    wp_step
    wp_step
    sym_block
    wp_done
  · have hv : v12 = 0#128 := Classical.byContradiction fun h => hbad (Or.inl h)
    have hx : x24 = 0#64 := Classical.byContradiction fun h => hbad (Or.inr h)
    have he : (BitVec.truncate 64 v12 |||
        BitVec.truncate 64 (v12 >>> 64 &&& 18446744073709551615#128) ||| x24) = 0#64 :=
      (finish_test_eq_zero_iff v12 x24).mpr ⟨hv, hx⟩
    by_cases hstr : x22 ≠ 0#64
    · rw [stage1Result_unclosed x2 x19 hv hx hstr, em1]
      wp_step
      wp_step
      sym_block
      wp_done
    · have hz : x22 = 0#64 := Classical.byContradiction hstr
      rw [stage1Result_count x2 x19 hv hx hz]
      wp_step
      wp_step
      sym_block
      wp_done

/-- `.Lepilogue` (`base + Stage1Labels.epilogue` → saved `lr`): reload `x19..x30`, `d8..d15`, pop the frame,
    `ret`. -/
theorem epilogue_restore (base : BitVec 64) (st : State) (spv : BitVec 64) (c : CalleeSaved)
    (hpc : st.pc = base + Stage1Labels.epilogue) (hrun : st.status = .Running)
    (hsp : st.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) c.x30 st (frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = st.readReg64 .x0 ∧
          sf.sp = spv + 224#64 ∧
          sf.readReg64 .x18 = st.readReg64 .x18 ∧
          sf.readReg64 .x19 = c.x19 ∧
          sf.readReg64 .x20 = c.x20 ∧
          sf.readReg64 .x21 = c.x21 ∧
          sf.readReg64 .x22 = c.x22 ∧
          sf.readReg64 .x23 = c.x23 ∧
          sf.readReg64 .x24 = c.x24 ∧
          sf.readReg64 .x25 = c.x25 ∧
          sf.readReg64 .x26 = c.x26 ∧
          sf.readReg64 .x27 = c.x27 ∧
          sf.readReg64 .x28 = c.x28 ∧
          sf.readReg64 .x29 = c.x29 ∧
          sf.readReg64 .x30 = c.x30 ∧
          sf.readVReg128 8#5 = c.d8.zeroExtend 128 ∧
          sf.readVReg128 9#5 = c.d9.zeroExtend 128 ∧
          sf.readVReg128 10#5 = c.d10.zeroExtend 128 ∧
          sf.readVReg128 11#5 = c.d11.zeroExtend 128 ∧
          sf.readVReg128 12#5 = c.d12.zeroExtend 128 ∧
          sf.readVReg128 13#5 = c.d13.zeroExtend 128 ∧
          sf.readVReg128 14#5 = c.d14.zeroExtend 128 ∧
          sf.readVReg128 15#5 = c.d15.zeroExtend 128)
        (frameSlots spv c)) := by
  change st.pc = base + 0x428#64 at hpc
  have hf428 := stage1_fetch base stage1_decode_0x428
  have hf42c := stage1_fetch base stage1_decode_0x42c
  have hf430 := stage1_fetch base stage1_decode_0x430
  have hf434 := stage1_fetch base stage1_decode_0x434
  have hf438 := stage1_fetch base stage1_decode_0x438
  have hf43c := stage1_fetch base stage1_decode_0x43c
  have hf440 := stage1_fetch base stage1_decode_0x440
  have hf444 := stage1_fetch base stage1_decode_0x444
  have hf448 := stage1_fetch base stage1_decode_0x448
  have hf44c := stage1_fetch base stage1_decode_0x44c
  have hf450 := stage1_fetch base stage1_decode_0x450
  have hf454 := stage1_fetch base stage1_decode_0x454
  generalize stage1WordsProgram base = prog at *
  simp only [frameSlots]
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  sym_block
  wp_done

/-- **`.Lfinish` / `.Lret_utf8_err` / `.Lret_unclosed` / `.Lepilogue`**
    (`base + Stage1Labels.finish` → saved `lr`, i.e. `c.x30`): computes the return value
    `stage1Result v12 x24 x22 x2 x19` in `x0`, restores `x19..x30` and `d8..d15` from the frame
    (`ldp d` zero-extends, so `v8..v15` end as the zero-extended saved low halves), pops the
    224-byte frame, preserves `x18`, and returns. -/
theorem stage1_finish_epilogue_spec (base : BitVec 64) (s : State) (spv : BitVec 64)
    (c : CalleeSaved) (v12 : BitVec 128) (x24 x22 x2 x19 : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.finish) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hv12 : s.readVReg128 12#5 = v12) (h24 : s.readReg64 .x24 = x24)
    (h22 : s.readReg64 .x22 = x22) (h2 : s.readReg64 .x2 = x2) (h19 : s.readReg64 .x19 = x19) :
    SepWP (stage1WordsProgram base) c.x30 s (frameSlots spv c)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = stage1Result v12 x24 x22 x2 x19 ∧
          sf.sp = spv + 224#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          sf.readReg64 .x19 = c.x19 ∧
          sf.readReg64 .x20 = c.x20 ∧
          sf.readReg64 .x21 = c.x21 ∧
          sf.readReg64 .x22 = c.x22 ∧
          sf.readReg64 .x23 = c.x23 ∧
          sf.readReg64 .x24 = c.x24 ∧
          sf.readReg64 .x25 = c.x25 ∧
          sf.readReg64 .x26 = c.x26 ∧
          sf.readReg64 .x27 = c.x27 ∧
          sf.readReg64 .x28 = c.x28 ∧
          sf.readReg64 .x29 = c.x29 ∧
          sf.readReg64 .x30 = c.x30 ∧
          sf.readVReg128 8#5 = c.d8.zeroExtend 128 ∧
          sf.readVReg128 9#5 = c.d9.zeroExtend 128 ∧
          sf.readVReg128 10#5 = c.d10.zeroExtend 128 ∧
          sf.readVReg128 11#5 = c.d11.zeroExtend 128 ∧
          sf.readVReg128 12#5 = c.d12.zeroExtend 128 ∧
          sf.readVReg128 13#5 = c.d13.zeroExtend 128 ∧
          sf.readVReg128 14#5 = c.d14.zeroExtend 128 ∧
          sf.readVReg128 15#5 = c.d15.zeroExtend 128)
        (frameSlots spv c)) := by
  refine SepWP.seq (finish_front base s (frameSlots spv c) v12 x24 x22 x2 x19 hpc hrun hv12 h24
    h22 h2 h19) ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, msp, m18⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (epilogue_restore base sm spv c hpcm hrunm (msp.trans hsp) halign) ?_
  intro sf Pf _ _ ⟨⟨f0, fsp, f18, frest⟩, hentf⟩
  exact ⟨⟨f0.trans m0, fsp, f18.trans m18, frest⟩, hentf⟩

end SimdJson.Proofs.TailCopyAsm
