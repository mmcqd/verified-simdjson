import SimdJson.Exe.ParsePhase.Alloc
import SimdJson.Exe.ParsePhase.WorkMem

/-!
# Parse phase: writing the result

From `0x104` (Stage 2 returned `nw ≥ 0`): store the header `[nw] [3 len + 64]` at `x21 + 48`,
write the header and the first `nw` tape words (adjacent), then the string buffer, and exit 0.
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

/-- **Writing the result** (from `0x104`, Stage 2 having returned `nw`). -/
theorem pp_writes (inputs : ProcessInputs) (t : State) (n nw : Nat) (w : BitVec 64)
    (tape : Nat → BitVec 64) (str : List (BitVec 8)) (A B : BitVec 64) (F : SepProp)
    (v : DomValue)
    (hpc : t.pc = 0x400104#64) (hrun : t.status = .Running)
    (hx0 : t.readReg64 .x0 = BitVec.ofNat 64 nw) (hx20 : t.readReg64 .x20 = BitVec.ofNat 64 n)
    (hx21 : t.readReg64 .x21 = w) (hx26 : t.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n))
    (hn : n < 2 ^ 31) (hnw : nw ≤ 2 * (n + 1)) (hstr : str.length = 3 * n + 64)
    (hw : w.toNat + workBytes n ≤ 2 ^ 40) (htr : t.trace = [])
    (hsz : inputs.stdin.length < inputLimit)
    (hv : (parseJson (toByteArray inputs.stdin)).bind toDom = some v)
    (hdec : decodeTape (Stage2.tapeImage tape str nw) = some v) :
    SepWP exeProgram exitSvc t
      (((w + 48#64) ↦₆₄ A) ∗ ((w + 56#64) ↦₆₄ B) ∗ u64Buf (w + 64#64) (2 * (n + 1)) tape ∗
        ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F)
      (fun sf _ => ExitReady inputs sf) (oomP inputs) := by
  have hf0 := pp_fetch (pc := 0x400104#64) pp_decode_0x104
  have hf1 := pp_fetch (pc := 0x400108#64) pp_decode_0x108
  have hf2 := pp_fetch (pc := 0x40010c#64) pp_decode_0x10c
  have hf3 := pp_fetch (pc := 0x400110#64) pp_decode_0x110
  have hf4 := pp_fetch (pc := 0x400114#64) pp_decode_0x114
  have hf5 := pp_fetch (pc := 0x400118#64) pp_decode_0x118
  have hf6 := pp_fetch (pc := 0x40011c#64) pp_decode_0x11c
  have hf7 := pp_fetch (pc := 0x400120#64) pp_decode_0x120
  have hf8 := pp_fetch (pc := 0x400124#64) pp_decode_0x124
  have hf9 := pp_fetch (pc := 0x400128#64) pp_decode_0x128
  have hT : (BitVec.ofNat 64 (w.toNat)) = w := by simp
  have hwn : w.toNat + oStr n + (3 * n + 64) ≤ 2 ^ 40 := by have := pp_oStr_end n; omega
  sym_block 6
  have e27 : BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1 + 64#64 = BitVec.ofNat 64 str.length := by
    rw [hstr]; apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 n).toNat = n := pp_ofNat_toNat (by omega)
    rw [pp_ofNat_toNat (by omega)]
    generalize BitVec.ofNat 64 n = X at h1
    bv_omega
  have e2 : BitVec.ofNat 64 nw <<< 3 + 16#64 = BitVec.ofNat 64 (16 + 8 * nw) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 nw).toNat = nw := pp_ofNat_toNat (by omega)
    rw [pp_ofNat_toNat (by omega)]
    generalize BitVec.ofNat 64 nw = X at h1
    bv_omega
  rw [e27, e2]
  rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc ((w + 48#64) ↦₆₄ _),
    pp_hdr_join w _ _ (2 * (n + 1)) nw hnw tape]
  generalize hb1 : unpack64 (BitVec.ofNat 64 nw) ++ unpack64 (BitVec.ofNat 64 str.length) ++
    Stage2.u64Bytes nw tape = bs1
  have hb1len : bs1.length = 16 + 8 * nw := by
    rw [← hb1]; simp [SimdJson.Pipeline.u64Bytes_length']; omega
  refine pp_step_bl (by simp) (by simp [hrun]) hf6 ?_
  refine pp_call (pp_write_all bs1.length bs1 _ (w + 48#64) rfl (by simp) (by simp [hrun])
    (by simp) (by simp [hb1len]) (by omega) ?_) (by rw [sepConj_assoc]; exact Entails.refl _) ?_
  · rw [BitVec.toNat_add, hb1len]; simp only [BitVec.toNat_ofNat]
    unfold workBytes at hw; omega
  intro s1 P1 hpc1 hrun1 ⟨hP1, htr1, hsp1, hreg1⟩
  have s1pc : s1.pc = 0x400120#64 := by rw [hpc1]; simp
  have s1x26 : s1.readReg64 .x26 = w + BitVec.ofNat 64 (oStr n) := by
    rw [hreg1 _ (by simp)]; simp [hx26]
  have s1x27 : s1.readReg64 .x27 = BitVec.ofNat 64 str.length := by
    rw [hreg1 _ (by simp)]; simp
  have s1tr : s1.trace = TraceEvent.ofBytes .stdout bs1 := by
    rw [htr1]; simp [htr]
  clear hreg1 htr1 hpc1
  sym_block 2
  generalize hU : (u64Buf (w + 48#64 + BitVec.ofNat 64 (16 + 8 * nw)) (2 * (n + 1) - nw)
    fun i => tape (nw + i)) = U
  have hre : (P1 ∗ U ∗ ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ F) =
      ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ str) ∗ (P1 ∗ U ∗ F) := by ac_rfl
  rw [hre]
  refine pp_step_bl (by simp) (by simp [hrun1]) hf9 ?_
  refine pp_call (pp_write_all str.length str _ (w + BitVec.ofNat 64 (oStr n)) rfl (by simp)
    (by simp [hrun1]) (by simp [s1x26]) (by simp [s1x27]) (by omega) ?_) (Entails.refl _) ?_
  · have ho : oStr n < 2 ^ 40 := by unfold oStr oIdx oBm; omega
    have e : (w + BitVec.ofNat 64 (oStr n)).toNat = w.toNat + oStr n := by
      rw [BitVec.toNat_add, pp_ofNat_toNat (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [e]; omega
  intro s2 P2 hpc2 hrun2 ⟨_, htr2, _, _⟩
  refine pp_ok_exit inputs s2 _ (by rw [hpc2]; simp) hrun2 ?_ ?_
  · rw [htr2]; simp [s1tr, traceStreamBytes_append]
  · have hout : ProcessOutcome.traceStreamBytes .stdout s2.trace = bs1 ++ str := by
      rw [htr2]; simp [s1tr, traceStreamBytes_append]
    rw [hout]
    refine pp_correct_accept _ hsz v hv _ ?_
    rw [← hb1, ← hdec]
    exact pp_decodeOutput nw tape str (by omega)

end SimdJson.Exe.ParsePhase
