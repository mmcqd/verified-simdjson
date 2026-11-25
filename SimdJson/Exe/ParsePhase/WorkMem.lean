import SimdJson.Exe.ParsePhase.Layout
import SimdJson.Proofs.PipelineLemmas

/-!
# Parse phase: the work area as separate pieces, and calls with a frame

`pp_work_split`: the zero-filled work area is the `extra` block (two words), 32 unused bytes,
the output header (two words), the tape, the bitmap, the index array, the string buffer and the
rest of the last page. `pp_call`: run a callee's `SepWP` with a frame.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf u32Bytes)

/-- Offsets in the work area: the bitmap, the index array, the string buffer. -/
def oBm (n : Nat) : Nat := 64 + 16 * (n + 1)
def oIdx (n : Nat) : Nat := oBm n + 8 * (n / 64 + 2)
def oStr (n : Nat) : Nat := oIdx n + 4 * (n + 16)

theorem pp_oStr_end (n : Nat) : oStr n + (3 * n + 64) = workBytes n := by
  unfold oStr oIdx oBm workBytes; omega

theorem pp_peel (a : BitVec 64) (off x y : Nat) :
    ((a + BitVec.ofNat 64 off) ↦ₛ List.replicate (x + y) 0#8) =
      ((a + BitVec.ofNat 64 off) ↦ₛ List.replicate x 0#8) ∗
        ((a + BitVec.ofNat 64 (off + x)) ↦ₛ List.replicate y 0#8) := by
  rw [List.replicate_add, pointsToBytes_append, List.length_replicate, BitVec.add_assoc,
    BitVec.ofNat_add]

theorem pp_u64Bytes_zero (k : Nat) :
    Stage2.u64Bytes k (fun _ => 0#64) = List.replicate (8 * k) 0#8 := by
  apply List.ext_getElem (by simp [SimdJson.Pipeline.u64Bytes_length'])
  intro i h1 h2
  simp [Stage2.u64Bytes]

theorem pp_u32Bytes_zero (k : Nat) :
    u32Bytes k (fun _ => 0#32) = List.replicate (4 * k) 0#8 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [u32Bytes]

theorem pp_cell_zero (a : BitVec 64) : (a ↦ₛ List.replicate 8 0#8) = (a ↦₆₄ 0#64) := by
  rw [pointsTo64_eq_pointsToBytes]; rfl

theorem pp_u64Buf_zero (a : BitVec 64) (k : Nat) :
    u64Buf a k (fun _ => 0#64) = (a ↦ₛ List.replicate (8 * k) 0#8) := by
  rw [SimdJson.Pipeline.u64Buf_eq_bytes', pp_u64Bytes_zero]

theorem pp_u32Buf_zero (a : BitVec 64) (k : Nat) :
    u32Buf a k (fun _ => 0#32) = (a ↦ₛ List.replicate (4 * k) 0#8) := by
  unfold u32Buf; rw [pp_u32Bytes_zero]

/-- The pieces of the work area at `w`. -/
def WorkPieces (w : BitVec 64) (n : Nat) : SepProp :=
  (w ↦₆₄ 0#64) ∗ ((w + 8#64) ↦₆₄ 0#64) ∗ ((w + 16#64) ↦ₛ List.replicate 32 0#8) ∗
  ((w + 48#64) ↦₆₄ 0#64) ∗ ((w + 56#64) ↦₆₄ 0#64) ∗
  u64Buf (w + 64#64) (2 * (n + 1)) (fun _ => 0#64) ∗
  u64Buf (w + BitVec.ofNat 64 (oBm n)) (n / 64 + 2) (fun _ => 0#64) ∗
  u32Buf (w + BitVec.ofNat 64 (oIdx n)) (n + 16) (fun _ => 0#32) ∗
  ((w + BitVec.ofNat 64 (oStr n)) ↦ₛ List.replicate (3 * n + 64) 0#8) ∗
  ((w + BitVec.ofNat 64 (workBytes n)) ↦ₛ List.replicate (workPages n - workBytes n) 0#8)

theorem pp_work_split (w : BitVec 64) (n : Nat) :
    (w ↦ₛ List.replicate (workPages n) 0#8) = WorkPieces w n := by
  have hle : workBytes n ≤ workPages n := by unfold workPages workBytes; omega
  have e : workPages n = 8 + (8 + (32 + (8 + (8 + (16 * (n + 1) + (8 * (n / 64 + 2) +
      (4 * (n + 16) + ((3 * n + 64) + (workPages n - workBytes n))))))))) := by
    unfold workBytes at hle ⊢; omega
  have e0 : w = w + BitVec.ofNat 64 0 := by simp
  conv => lhs; rw [e, e0]
  rw [pp_peel w 0 8, pp_peel w (0 + 8) 8, pp_peel w (0 + 8 + 8) 32,
    pp_peel w (0 + 8 + 8 + 32) 8, pp_peel w (0 + 8 + 8 + 32 + 8) 8,
    pp_peel w (0 + 8 + 8 + 32 + 8 + 8) (16 * (n + 1)),
    pp_peel w (0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1)) (8 * (n / 64 + 2)),
    pp_peel w (0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) + 8 * (n / 64 + 2)) (4 * (n + 16)),
    pp_peel w (0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) + 8 * (n / 64 + 2) + 4 * (n + 16))
      (3 * n + 64)]
  unfold WorkPieces
  rw [pp_u64Buf_zero, pp_u64Buf_zero, pp_u32Buf_zero, ← pp_cell_zero, ← pp_cell_zero,
    ← pp_cell_zero, ← pp_cell_zero]
  have o1 : 0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) = oBm n := by unfold oBm; omega
  have o2 : 0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) + 8 * (n / 64 + 2) = oIdx n := by
    unfold oIdx oBm; omega
  have o3 : 0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) + 8 * (n / 64 + 2) + 4 * (n + 16) = oStr n := by
    unfold oStr oIdx oBm; omega
  have o4 : 0 + 8 + 8 + 32 + 8 + 8 + 16 * (n + 1) + 8 * (n / 64 + 2) + 4 * (n + 16) +
      (3 * n + 64) = workBytes n := by
    rw [o3]; exact pp_oStr_end n
  rw [o4, o3, o2, o1]
  rw [show 8 * (2 * (n + 1)) = 16 * (n + 1) by omega]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add, Nat.reduceAdd]

/-- Run a callee's `SepWP` (no out-of-memory exit) inside a larger context, with frame `F`. -/
theorem pp_call {prog : Program} {ret tgt : BitVec 64} {e : State} {P1 F Pfull : SepProp}
    {post1 : State → SepProp → Prop} {Q : State → SepProp → Prop} {oom : State → SepProp}
    (hK : SepWP prog ret e P1 post1)
    (hsplit : Pfull ⊢ P1 ∗ F)
    (hcont : ∀ sf P₀, sf.pc = ret → sf.status = .Running → post1 sf P₀ →
      SepWP prog tgt sf (P₀ ∗ F) Q oom) :
    SepWP prog tgt e Pfull Q oom := by
  refine SepWP.weaken_pre hsplit ?_
  have h2 := SimdJson.Pipeline.SepWP.frame_exists (F := F) hK
  have h3 : SepWP prog ret e (P1 ∗ F) (fun sf Pf => ∃ P₀, (Pf ⊢ P₀ ∗ F) ∧ post1 sf P₀) oom :=
    SepWP.mono h2 (fun _ _ _ _ h => h)
  refine SepWP.seq h3 ?_
  intro sm Pm hpc hrun ⟨P₀, hent, hp⟩
  exact SepWP.weaken_pre hent (hcont sm P₀ hpc hrun hp)

end SimdJson.Exe.ParsePhase
