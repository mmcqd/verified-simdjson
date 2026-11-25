import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage1Compose
import SimdJson.Proofs.Stage1Consts

/-!
# 4-Slot Stage 1A → 1B Ring Buffer Invariant

In the 3-mode ring-buffered kernel, Stage 1B (flatten) runs 4 blocks behind Stage 1A via a
4-slot `uint64_t` ring buffer at `[sp, sp + 32)` indexed by `x16 = 8 * (n % 4)`:
* Initially (`n = 0`): all 4 slots hold `0#64` and `x16 = 0#64`.
* On block `n`: Stage 1A computes `blockMask input n`, pops slot `n % 4` (`ringMask input n`),
  writes `blockMask input n` (= `ringMask input (n + 4)`) into slot `n % 4`, and advances
  `x16 := (x16 + 8) & 24 = 8 * ((n + 1) % 4)`.
* Stage 1B flattens `ringMask input n` at `baseIdxOf n = 64 * n - 256`:
  - For `n < 4`, `ringMask input n = 0#64` emits 0 indices (`written` unchanged, `n - 4 = 0`).
  - For `n ≥ 4`, `ringMask input n = blockMask input (n - 4)` emits block `n - 4`'s indices
    at `64 * (n - 4)`, advancing `written` from block `n - 4` to block `n - 3`.
* At `.Ldrain_ring` (after `n = numBlocks input` blocks): 4 drain iterations pop slots
  `(n + k) % 4` for `k = 0, 1, 2, 3`, discharging the remaining masks up to `(n + 4) - 4 = n`.
-/

namespace SimdJson.Proofs.Stage1Ring

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Consts

/-- Structural mask produced by Stage 1A for block `b` (0-indexed). -/
def blockMask (input : ByteArray) (b : Nat) : BitVec 64 :=
  (stage1BlockStep (blockBytes input b) (stage1Blocks input b).2).1

/-- Padded mask sequence: indices `0..3` are `0#64`, and index `b + 4` is `blockMask input b`. -/
def ringMask (input : ByteArray) (i : Nat) : BitVec 64 :=
  if i < 4 then 0#64 else blockMask input (i - 4)

/-- 4-slot 64-bit ring buffer in stack memory at `[spv, spv + 32)`. -/
def ringMem (spv : BitVec 64) (r : Fin 4 → BitVec 64) : SepProp :=
  (spv ↦₆₄ r 0) ∗ ((spv + 8#64) ↦₆₄ r 1) ∗ ((spv + 16#64) ↦₆₄ r 2) ∗ ((spv + 24#64) ↦₆₄ r 3)

/-- Zero-initialized ring contents (`n = 0`). -/
def ringZero : Fin 4 → BitVec 64 := fun _ => 0#64

/-- Update slot `idx` of a 4-slot ring. -/
def ringSet (r : Fin 4 → BitVec 64) (idx : Fin 4) (v : BitVec 64) : Fin 4 → BitVec 64 :=
  fun i => if i = idx then v else r i

/-- Remainder of `ringMem` excluding slot `idx`. -/
def ringRest (spv : BitVec 64) (r : Fin 4 → BitVec 64) : Fin 4 → SepProp
  | ⟨0, _⟩ => ((spv + 8#64) ↦₆₄ r 1) ∗ ((spv + 16#64) ↦₆₄ r 2) ∗ ((spv + 24#64) ↦₆₄ r 3)
  | ⟨1, _⟩ => (spv ↦₆₄ r 0) ∗ ((spv + 16#64) ↦₆₄ r 2) ∗ ((spv + 24#64) ↦₆₄ r 3)
  | ⟨2, _⟩ => (spv ↦₆₄ r 0) ∗ ((spv + 8#64) ↦₆₄ r 1) ∗ ((spv + 24#64) ↦₆₄ r 3)
  | ⟨3, _⟩ => (spv ↦₆₄ r 0) ∗ ((spv + 8#64) ↦₆₄ r 1) ∗ ((spv + 16#64) ↦₆₄ r 2)

/-- Focus slot `idx` out of `ringMem spv r`. -/
theorem ringMem_focus (spv : BitVec 64) (r : Fin 4 → BitVec 64) (idx : Fin 4) :
    ringMem spv r = ((spv + BitVec.ofNat 64 (8 * idx.val)) ↦₆₄ r idx) ∗ ringRest spv r idx := by
  rcases idx with ⟨k, hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simp [ringMem, ringRest]
  · simp only [ringMem, ringRest, Nat.mul_one]; ac_rfl
  · simp only [ringMem, ringRest]; change _ = ((spv + 16#64) ↦₆₄ r 2) ∗ _; ac_rfl
  · simp only [ringMem, ringRest]; change _ = ((spv + 24#64) ↦₆₄ r 3) ∗ _; ac_rfl

/-- Unfocus slot `idx` with updated value `v` back into `ringMem spv (ringSet r idx v)`. -/
theorem ringMem_unfocus (spv : BitVec 64) (r : Fin 4 → BitVec 64) (idx : Fin 4) (v : BitVec 64) :
    ((spv + BitVec.ofNat 64 (8 * idx.val)) ↦₆₄ v) ∗ ringRest spv r idx =
      ringMem spv (ringSet r idx v) := by
  rcases idx with ⟨k, hk⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · simp [ringMem, ringRest, ringSet]
  · simp only [ringMem, ringRest, ringSet, Nat.mul_one]; ac_rfl
  · simp only [ringMem, ringRest, ringSet]; change ((spv + 16#64) ↦₆₄ v) ∗ _ = _; ac_rfl
  · simp only [ringMem, ringRest, ringSet]; change ((spv + 24#64) ↦₆₄ v) ∗ _ = _; ac_rfl

/-- Ring buffer invariant after `n` blocks have been pushed by Stage 1A (and `n` slots popped):
    `x16 = 8 * (n % 4)` and for each `j ∈ {0, 1, 2, 3}`, slot `(n + j) % 4` holds
    `ringMask input (n + j)`. -/
structure RingState (input : ByteArray) (n : Nat) (r : Fin 4 → BitVec 64) (x16 : BitVec 64) : Prop where
  idx : x16 = BitVec.ofNat 64 (8 * (n % 4))
  slots : ∀ j : Fin 4, r ⟨(n + j.val) % 4, by omega⟩ = ringMask input (n + j.val)

theorem ringState_init (input : ByteArray) : RingState input 0 ringZero 0#64 where
  idx := rfl
  slots j := by
    simp [ringZero, ringMask, j.isLt]

/-- Reading the current slot `n % 4` yields `ringMask input n`. -/
theorem RingState.peek {input : ByteArray} {n : Nat} {r : Fin 4 → BitVec 64} {x16 : BitVec 64}
    (h : RingState input n r x16) :
    r ⟨n % 4, by omega⟩ = ringMask input n := by
  have := h.slots ⟨0, by omega⟩
  simpa using this

/-- Advancing `x16`: `((8 * (n % 4)) + 8) &&& 24 = 8 * ((n + 1) % 4)`. -/
theorem ringIdx_advance (n : Nat) :
    (BitVec.ofNat 64 (8 * (n % 4)) + 8#64) &&& 24#64 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · have hn : (n + 1) % 4 = 1 := by omega
    rw [h0, hn]; decide
  · have hn : (n + 1) % 4 = 2 := by omega
    rw [h1, hn]; decide
  · have hn : (n + 1) % 4 = 3 := by omega
    rw [h2, hn]; decide
  · have hn : (n + 1) % 4 = 0 := by omega
    rw [h3, hn]; decide

/-- Pushing `blockMask input n` into slot `n % 4` and advancing `x16` preserves `RingState` for `n + 1`. -/
theorem RingState.push {input : ByteArray} {n : Nat} {r : Fin 4 → BitVec 64} {x16 : BitVec 64}
    (h : RingState input n r x16) :
    RingState input (n + 1) (ringSet r ⟨n % 4, by omega⟩ (blockMask input n))
      ((x16 + 8#64) &&& 24#64) where
  idx := by rw [h.idx, ringIdx_advance]
  slots j := by
    unfold ringSet
    by_cases hj : j.val = 3
    · have heq : (⟨(n + 1 + j.val) % 4, by omega⟩ : Fin 4) = ⟨n % 4, by omega⟩ := by
        ext; dsimp only; omega
      simp only [heq, ↓reduceIte]
      unfold ringMask
      have hge : ¬ (n + 1 + j.val < 4) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : n + 1 + j.val - 4 = n := by omega
      rw [hsub]
    · have hne : (⟨(n + 1 + j.val) % 4, by omega⟩ : Fin 4) ≠ ⟨n % 4, by omega⟩ := by
        intro hc
        have := congrArg Fin.val hc
        dsimp only at this
        omega
      simp only [hne, ↓reduceIte]
      have hslot := h.slots ⟨j.val + 1, by omega⟩
      dsimp only at hslot
      have hidx : (⟨(n + 1 + j.val) % 4, by omega⟩ : Fin 4) = ⟨(n + (j.val + 1)) % 4, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx, hslot]
      rw [show n + (j.val + 1) = n + 1 + j.val by omega]

theorem bitsOfU64_zero : bitsOfU64 0#64 = [] := by decide

/-- Flattening `ringMask input m` advances the written count from `(stage1Blocks input (m - 4))`
    to `(stage1Blocks input ((m + 1) - 4))` — uniformly for both `m < 4` and `m ≥ 4`. -/
theorem ringMask_flatten_length (input : ByteArray) (m : Nat) :
    (stage1Blocks input ((m + 1) - 4)).1.length =
      (stage1Blocks input (m - 4)).1.length + (bitsOfU64 (ringMask input m)).length := by
  by_cases hm : m < 4
  · have h1 : m - 4 = 0 := by omega
    have h2 : (m + 1) - 4 = 0 := by omega
    simp [h1, h2, ringMask, hm, bitsOfU64_zero]
  · have hsub1 : (m + 1) - 4 = (m - 4) + 1 := by omega
    rw [hsub1]
    have hrm : ringMask input m = blockMask input (m - 4) := by simp [ringMask, hm]
    rw [hrm]
    have hsucc : (stage1Blocks input ((m - 4) + 1)).1 =
        (stage1Blocks input (m - 4)).1 ++
          (bitsOfU64 (blockMask input (m - 4))).map (64 * (m - 4) + ·) := rfl
    rw [hsucc, List.length_append, List.length_map]

/-- Flattening `ringMask input m` at `baseIdxOf m` extends the output-array invariant from
    block `m - 4` to block `(m + 1) - 4` — uniformly for both `m < 4` and `m ≥ 4`. -/
theorem ringMask_flatten_written (input : ByteArray) (m : Nat) (arr arr' : Nat → BitVec 32)
    (hprev : ∀ j (hj : j < (stage1Blocks input (m - 4)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input (m - 4)).1[j]))
    (hkeep : ∀ i, i < (stage1Blocks input (m - 4)).1.length → arr' i = arr i)
    (hemit : ∀ j (hj : j < (bitsOfU64 (ringMask input m)).length),
      arr' ((stage1Blocks input (m - 4)).1.length + j) =
        baseIdxOf m + BitVec.ofNat 32 ((bitsOfU64 (ringMask input m))[j])) :
    ∀ j (hj : j < (stage1Blocks input ((m + 1) - 4)).1.length),
      arr' j = BitVec.ofNat 32 ((stage1Blocks input ((m + 1) - 4)).1[j]) := by
  by_cases hm : m < 4
  · intro j hj
    have h0 : (m + 1) - 4 = 0 := by omega
    have hlen0 : (stage1Blocks input 0).1.length = 0 := rfl
    rw [h0, hlen0] at hj
    omega
  · have hge : 4 ≤ m := by omega
    have hsub1 : (m + 1) - 4 = (m - 4) + 1 := by omega
    have hrm : ringMask input m = blockMask input (m - 4) := by simp [ringMask, hm]
    intro j hj
    have hsucc : (stage1Blocks input ((m - 4) + 1)).1 =
        (stage1Blocks input (m - 4)).1 ++
          (bitsOfU64 (blockMask input (m - 4))).map (64 * (m - 4) + ·) := rfl
    simp only [hsub1] at hj ⊢
    by_cases hlt : j < (stage1Blocks input (m - 4)).1.length
    · rw [hkeep j hlt, hprev j hlt]
      congr 1
      simp only [hsucc, List.getElem_append_left hlt]
    · have hj' : j - (stage1Blocks input (m - 4)).1.length <
          (bitsOfU64 (ringMask input m)).length := by
        rw [hrm]
        rw [hsucc, List.length_append, List.length_map] at hj
        omega
      have heq : j = (stage1Blocks input (m - 4)).1.length +
          (j - (stage1Blocks input (m - 4)).1.length) := by omega
      conv => lhs; rw [heq]
      rw [hemit _ hj', baseIdxOf_ge4 hge, ← BitVec.ofNat_add]
      congr 1
      simp only [hsucc, List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_map, hrm]

end SimdJson.Proofs.Stage1Ring
