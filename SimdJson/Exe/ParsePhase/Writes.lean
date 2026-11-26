import SimdJson.Exe.ParsePhase.Alloc
import SimdJson.Exe.ParsePhase.WorkMem
import SimdJson.Exe.ParsePhase.Walk

/-!
# Parse phase: writing the result

From `0x104` (Stage 2 returned `nw ≥ 0`): `bl .Lexe_used` (`pp_walk`) leaves in `x27` the number
`e` of string-buffer bytes in use; store the header `[nw] [e]` at `x21 + 48`, write the header
and the first `nw` tape words (adjacent), then, unless `e = 0`, the first `e` bytes of the string
buffer, and exit 0.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

theorem pp_hdr_join (w : BitVec 64) (A B : BitVec 64) (T nw : Nat) (h : nw ≤ T)
    (f : Nat → BitVec 64) :
    ((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) T f =
      ((w + 48#64) ↦ₛ (unpack64 A ++ unpack64 B ++ Stage2.u64Bytes nw f)) ∗
        u64Buf (w + 48#64 + BitVec.ofNat 64 (16 + 8 * nw)) (T - nw) (fun i => f (nw + i)) := by
  have hs := SimdJson.Pipeline.u64Buf_split (w + 64#64) nw (T - nw) f
  rw [Nat.add_sub_cancel' h] at hs
  rw [hs, SimdJson.Pipeline.u64Buf_eq_bytes' (w + 64#64) nw, pointsToBytes_append,
    pointsToBytes_append, pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes]
  simp only [List.length_append, unpack64_length, BitVec.add_assoc, BitVec.reduceAdd,
    SimdJson.Pipeline.u64Bytes_length']
  have e : (64#64 : BitVec 64) + BitVec.ofNat 64 (8 * nw) = 48#64 + BitVec.ofNat 64 (16 + 8 * nw) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e]
  simp only [sepConj_assoc]
  rfl

/-- After the header and the tape (at `0x11c`): `mov x1, x26; mov x2, x27; cbz x27, .Lexe_done;
    bl .Lexe_write_all`, then exit 0. The output so far is `bs1`; `bs1 ++ str.take e` is what
    `Correct` accepts. -/
theorem pp_writes_strings (inputs : ProcessInputs) (s1 : State) (e : Nat) (a : BitVec 64)
    (str : List (BitVec 8)) (bs1 : List (BitVec 8)) (Q : SepProp)
    (hpc : s1.pc = 0x40011c#64) (hrun : s1.status = .Running)
    (hx26 : s1.readReg64 .x26 = a) (hx27 : s1.readReg64 .x27 = BitVec.ofNat 64 e)
    (htr : s1.trace = TraceEvent.ofBytes .stdout bs1)
    (he : e ≤ str.length) (ha : a.toNat + str.length ≤ 2 ^ 40)
    (hok : Correct (toByteArray inputs.stdin) 0 (toByteArray (bs1 ++ str.take e))) :
    SepWP exeProgram exitSvc s1 ((a ↦ₛ str) ∗ Q)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x40011c#64) pp_decode_0x11c
  have hf1 := pp_fetch (pc := 0x400120#64) pp_decode_0x120
  have hf2 := pp_fetch (pc := 0x400124#64) pp_decode_0x124
  have hf3 := pp_fetch (pc := 0x400128#64) pp_decode_0x128
  have hout0 : ∀ s : State, s.trace = s1.trace →
      ProcessOutcome.traceStreamBytes .stdout s.trace = bs1 ∧
      ProcessOutcome.traceStreamBytes .stderr s.trace = [] := by
    intro s hs; rw [hs, htr]; simp [traceStreamBytes_append]
  by_cases he0 : e = 0
  · subst he0
    have hz : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [hz] at hx27
    sym_block 3
    refine pp_ok_exit inputs _ _ (by simp) (by simp [hrun]) (hout0 _ (by simp)).2 ?_
    rw [(hout0 _ (by simp)).1]
    simpa using hok
  · have hne : BitVec.ofNat 64 e ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact he0 this
    have hsplit : (a ↦ₛ str) = (a ↦ₛ str.take e) ∗ ((a + BitVec.ofNat 64 e) ↦ₛ str.drop e) := by
      conv => lhs; rw [← List.take_append_drop e str]
      rw [pointsToBytes_append, List.length_take, Nat.min_eq_left he]
    rw [hsplit, sepConj_assoc]
    sym_block 3
    refine pp_step_bl (by simp) (by simp [hrun]) hf3 ?_
    have hl : (str.take e).length = e := by rw [List.length_take]; omega
    refine pp_call (pp_write_all e (str.take e) _ a hl (by simp) (by simp [hrun])
      (by simp [hx26]) (by simp [hx27, hl]) (by omega) (by omega)) (Entails.refl _) ?_
    intro s2 P2 hpc2 hrun2 ⟨_, htr2, _, _⟩
    refine pp_ok_exit inputs s2 _ (by rw [hpc2]; simp) hrun2 ?_ ?_
    · rw [htr2]; simp [htr, traceStreamBytes_append]
    · have hout : ProcessOutcome.traceStreamBytes .stdout s2.trace = bs1 ++ str.take e := by
        rw [htr2]; simp [htr, traceStreamBytes_append]
      rw [hout]
      exact hok

/-- After `.Lexe_used` (at `0x108`, `x27 = e`): store the header, write header and tape, then
    the strings. -/
theorem pp_writes_header (inputs : ProcessInputs) (t : State) (n nw e : Nat) (w : BitVec 64)
    (tape : Nat → BitVec 64) (str : List (BitVec 8)) (A B : BitVec 64) (F : SepProp)
    (v : DomValue)
    (hpc : t.pc = 0x400108#64) (hrun : t.status = .Running)
    (hx0 : t.readReg64 .x0 = BitVec.ofNat 64 nw) (hx21 : t.readReg64 .x21 = w)
    (hx26 : t.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n))
    (hx27 : t.readReg64 .x27 = BitVec.ofNat 64 e)
    (hn : n < 2 ^ 31) (hnw : nw ≤ 2 * (n + 1)) (hstr : str.length = 3 * n + 64)
    (he : e ≤ str.length)
    (hw : w.toNat + workBytes n ≤ 2 ^ 40) (htr : t.trace = [])
    (hsz : inputs.stdin.length < inputLimit)
    (hv : (parseJson (toByteArray inputs.stdin)).bind toDom = some v)
    (hdec : decodeTape { Stage2.tapeImage tape str nw with
        strbuf := (Stage2.tapeImage tape str nw).strbuf.extract 0 e } = some v) :
    SepWP exeProgram exitSvc t
      (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf1 := pp_fetch (pc := 0x400108#64) pp_decode_0x108
  have hf2 := pp_fetch (pc := 0x40010c#64) pp_decode_0x10c
  have hf3 := pp_fetch (pc := 0x400110#64) pp_decode_0x110
  have hf4 := pp_fetch (pc := 0x400114#64) pp_decode_0x114
  have hf5 := pp_fetch (pc := 0x400118#64) pp_decode_0x118
  have hwn : w.toNat + oStr n + (3 * n + 64) ≤ 2 ^ 40 := by have := pp_oStr_end n; omega
  sym_block 4
  have e2 : BitVec.ofNat 64 nw <<< 3 + 16#64 = BitVec.ofNat 64 (16 + 8 * nw) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 nw).toNat = nw := pp_ofNat_toNat (by omega)
    rw [pp_ofNat_toNat (by omega)]
    generalize BitVec.ofNat 64 nw = X at h1
    bv_omega
  rw [e2]
  rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc ((w + 48#64) ↦₆₄ _),
    pp_hdr_join w _ _ (2 * (n + 1)) nw hnw tape]
  generalize hb1 : unpack64 (BitVec.ofNat 64 nw) ++ unpack64 (BitVec.ofNat 64 e) ++
    Stage2.u64Bytes nw tape = bs1
  have hb1len : bs1.length = 16 + 8 * nw := by
    rw [← hb1]; simp [SimdJson.Pipeline.u64Bytes_length']; omega
  refine pp_step_bl (by simp) (by simp [hrun]) hf5 ?_
  refine pp_call (pp_write_all bs1.length bs1 _ (w + 48#64) rfl (by simp) (by simp [hrun])
    (by simp) (by simp [hb1len]) (by omega) ?_) (by rw [sepConj_assoc]; exact Entails.refl _) ?_
  · rw [BitVec.toNat_add, hb1len]; simp only [BitVec.toNat_ofNat]
    unfold workBytes at hw; omega
  intro s1 P1 hpc1 hrun1 ⟨hP1, htr1, hsp1, hreg1⟩
  have s1pc : s1.pc = 0x40011c#64 := by rw [hpc1]; simp
  have s1x26 : s1.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n) := by
    rw [hreg1 _ (by simp)]; simp [hx26]
  have s1x27 : s1.readReg64 .x27 = BitVec.ofNat 64 e := by
    rw [hreg1 _ (by simp)]; simp [hx27]
  have s1tr : s1.trace = TraceEvent.ofBytes .stdout bs1 := by
    rw [htr1]; simp [htr]
  clear hreg1 htr1 hpc1
  generalize hU : (u64Buf (w + 48#64 + BitVec.ofNat 64 (16 + 8 * nw)) (2 * (n + 1) - nw)
    fun i => tape (nw + i)) = U
  have hre : (P1 ∗ U ∗ ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F) =
      ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ (P1 ∗ U ∗ F) := by ac_rfl
  rw [hre]
  have ho : (w + BitVec.ofNat 64 (oStr n)).toNat = w.toNat + oStr n := by
    have ho : oStr n < 2 ^ 40 := by unfold oStr oIdx oBm; omega
    rw [BitVec.toNat_add, pp_ofNat_toNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  refine pp_writes_strings inputs s1 e _ str bs1 _ s1pc hrun1 s1x26 s1x27 s1tr he
    (by rw [ho]; omega) ?_
  refine pp_correct_accept _ hsz v hv _ ?_
  rw [← hb1, ← hdec]
  exact pp_decodeOutput_used nw tape str e he (by omega)

/-- **Writing the result** (from `0x104`, Stage 2 having returned `nw`). -/
theorem pp_writes (inputs : ProcessInputs) (t : State) (n nw e : Nat) (w : BitVec 64)
    (tape : Nat → BitVec 64) (str : List (BitVec 8)) (A B : BitVec 64) (F : SepProp)
    (v : DomValue)
    (hpc : t.pc = 0x400104#64) (hrun : t.status = .Running)
    (hx0 : t.readReg64 .x0 = BitVec.ofNat 64 nw) (hx21 : t.readReg64 .x21 = w)
    (hx23 : t.readReg64 .x23 = w + 64#64)
    (hx26 : t.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n))
    (hn : n < 2 ^ 31) (hnw : nw ≤ 2 * (n + 1)) (hnw1 : 1 ≤ nw) (hstr : str.length = 3 * n + 64)
    (hw : w.toNat + workBytes n ≤ 2 ^ 40) (htr : t.trace = [])
    (hsz : inputs.stdin.length < inputLimit)
    (hv : (parseJson (toByteArray inputs.stdin)).bind toDom = some v)
    (hse : stringsEnd (Stage2.tapeImage tape str nw) = some e) (he : e ≤ str.length)
    (hdec : decodeTape { Stage2.tapeImage tape str nw with
        strbuf := (Stage2.tapeImage tape str nw).strbuf.extract 0 e } = some v) :
    SepWP exeProgram exitSvc t
      (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x400104#64) pp_decode_0x104
  have hwn : w.toNat + oStr n + (3 * n + 64) ≤ 2 ^ 40 := by have := pp_oStr_end n; omega
  have hcap : nw ≤ 2 * (n + 1) := hnw
  refine pp_step_bl hpc hrun hf0 ?_
  generalize hs0 : (t.writeReg64 Reg.x30 (0x400104#64 + 4#64)).setPC (0x400104#64 + 15244#64) = s0
  have s0pc : s0.pc = ExeLabels.used := by rw [← hs0]; simp
  have s0run : s0.status = .Running := by rw [← hs0]; simp [hrun]
  have s0x0 : s0.readReg64 .x0 = BitVec.ofNat 64 nw := by rw [← hs0]; simp [hx0]
  have s0x23 : s0.readReg64 .x23 = w + 64#64 := by rw [← hs0]; simp [hx23]
  have s0x26 : s0.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n) := by rw [← hs0]; simp [hx26]
  have s0x21 : s0.readReg64 .x21 = w := by rw [← hs0]; simp [hx21]
  have s0x30 : s0.readReg64 .x30 = 0x400108#64 := by rw [← hs0]; simp
  have s0tr : s0.trace = [] := by rw [← hs0]; simp [htr]
  clear hs0
  have hw64 : (w + 64#64).toNat = w.toNat + 64 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; unfold workBytes at hw; omega
  have hK := pp_walk s0 (u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
      ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str)) (w + 64#64) (w + BitVec.ofNat 64 (oStr n))
    tape str nw e s0pc s0run s0x0 s0x23 s0x26
    (fun i hi => SepLoad64.left (SepLoad64.of_eq
      (SimdJson.Proofs.Stage1Loop.u64Buf_focus (w + 64#64) (2 * (n + 1)) i tape (by omega))))
    (fun off hoff => SepLoad32.right (SepLoad32.of_pointsToBytes (F := emp)
      (by rw [sepConj_emp]) hoff rfl))
    hnw1 (by rw [hw64]; unfold workBytes at hw; omega) hse
  refine pp_call (F := ((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ F) hK ?_ ?_
  · have hre : (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F) =
        ((u64Buf (w + 64#64) (2 * (n + 1)) tape ∗ ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str)) ∗
          (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ F)) := by ac_rfl
    rw [hre]; exact Entails.refl _
  intro sf P₀ hpcf hrunf ⟨hP0, hx27f, htrf, _, hregf⟩
  subst hP0
  have hre : ((u64Buf (w + 64#64) (2 * (n + 1)) tape ∗ ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str)) ∗
      (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ F)) =
      (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F) := by ac_rfl
  rw [hre]
  exact pp_writes_header inputs sf n nw e w tape str A B F v (by rw [hpcf, s0x30]) hrunf
    (by rw [hregf _ (by simp [walkClobbers]), s0x0])
    (by rw [hregf _ (by simp [walkClobbers]), s0x21])
    (by rw [hregf _ (by simp [walkClobbers]), s0x26]) hx27f hn hnw hstr he hw
    (by rw [htrf, s0tr]) hsz hv hdec

end SimdJson.Exe.ParsePhase
