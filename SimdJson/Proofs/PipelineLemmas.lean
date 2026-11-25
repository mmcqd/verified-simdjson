import SimdJson.Proofs.PipelineStatement

/-!
# Bookkeeping for `pipeline_correct`

* `u64Bytes_add`, `u32Bytes_add`, `u64Buf_split`, `u32Buf_split`: word arrays split at an index;
* `u64Buf_eq_bytes'`: a `u64Buf` as its byte image;
* `SepWP.frame_exists`: frame a resource through an arbitrary postcondition;
* `Satisfies.to_ro_mid`: read-write to read-only for a byte block anywhere in a conjunction.
-/

namespace SimdJson.Pipeline

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf u64Buf_congr)
open SimdJson.Proofs.FlattenAsm (u32Buf u32Bytes)

theorem u64Bytes_add (m k : Nat) (f : Nat → BitVec 64) :
    Stage2.u64Bytes (m + k) f = Stage2.u64Bytes m f ++ Stage2.u64Bytes k (fun i => f (m + i)) := by
  unfold Stage2.u64Bytes
  rw [show 8 * (m + k) = 8 * m + 8 * k by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show (8 * m + i) / 8 = m + i / 8 by omega, show (8 * m + i) % 8 = i % 8 by omega]

theorem u32Bytes_add (m k : Nat) (f : Nat → BitVec 32) :
    u32Bytes (m + k) f = u32Bytes m f ++ u32Bytes k (fun i => f (m + i)) := by
  unfold u32Bytes
  rw [show 4 * (m + k) = 4 * m + 4 * k by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show (4 * m + i) / 4 = m + i / 4 by omega, show (4 * m + i) % 4 = i % 4 by omega]

theorem u64Bytes_congr (n : Nat) (f g : Nat → BitVec 64) (h : ∀ i, i < n → f i = g i) :
    Stage2.u64Bytes n f = Stage2.u64Bytes n g := by
  unfold Stage2.u64Bytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [h (i / 8) (by omega)]

theorem u64Bytes_length' (n : Nat) (f : Nat → BitVec 64) :
    (Stage2.u64Bytes n f).length = 8 * n := by
  simp [Stage2.u64Bytes]

theorem u64Bytes_succ' (n : Nat) (f : Nat → BitVec 64) :
    Stage2.u64Bytes (n + 1) f = unpack64 (f 0) ++ Stage2.u64Bytes n (fun i => f (i + 1)) := by
  rw [Nat.add_comm n 1, u64Bytes_add]
  refine congrArg (unpack64 (f 0) ++ ·) ?_
  simp only [Nat.add_comm 1]

theorem u64Buf_eq_bytes' (a : BitVec 64) (n : Nat) (f : Nat → BitVec 64) :
    u64Buf a n f = (a ↦ₛ Stage2.u64Bytes n f) := by
  induction n generalizing a f with
  | zero => simp [u64Buf, Stage2.u64Bytes, pointsToBytes_nil]
  | succ n ih =>
    rw [u64Bytes_succ', pointsToBytes_append, unpack64_length, ← pointsTo64_eq_pointsToBytes,
      u64Buf, ih]

theorem u64Buf_split (a : BitVec 64) (m k : Nat) (f : Nat → BitVec 64) :
    u64Buf a (m + k) f =
      u64Buf a m f ∗ u64Buf (a + BitVec.ofNat 64 (8 * m)) k (fun i => f (m + i)) := by
  rw [u64Buf_eq_bytes', u64Buf_eq_bytes', u64Buf_eq_bytes', u64Bytes_add, pointsToBytes_append,
    u64Bytes_length']

theorem u32Buf_split (a : BitVec 64) (m k : Nat) (f : Nat → BitVec 32) :
    u32Buf a (m + k) f =
      u32Buf a m f ∗ u32Buf (a + BitVec.ofNat 64 (4 * m)) k (fun i => f (m + i)) := by
  unfold u32Buf
  rw [u32Bytes_add, pointsToBytes_append, SimdJson.Proofs.FlattenAsm.u32Bytes_length]

/-- Frame `F` through a `SepWP` whose postcondition is arbitrary: the final context entails
    some context satisfying the old postcondition, framed with `F`. -/
theorem SepWP.frame_exists {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop}
    (h : SepWP prog target_pc s P post) :
    SepWP prog target_pc s (P ∗ F) (fun sf Pf => ∃ P₀, (Pf ⊢ P₀ ∗ F) ∧ post sf P₀) := by
  unfold SepWP at h ⊢
  intro R hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_mono (h (F ∗ R) hm) ?_ (fun _ _ ho => Satisfies.drop_mid ho)
  intro sf _ _ ⟨P₀, hmf, hp⟩
  exact ⟨P₀ ∗ F, by rw [sepConj_assoc]; exact hmf, P₀, Entails.refl _, hp⟩

/-- Read-write to read-only for a byte block in the middle of a conjunction. -/
theorem Satisfies.to_ro_mid {m : Memory} {F Q : SepProp} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : m ⊨ F ∗ ((a ↦ₛ bs) ∗ Q)) : m ⊨ F ∗ ((a ↦ᵣ bs) ∗ Q) := by
  have e1 : (F ∗ ((a ↦ₛ bs) ∗ Q)) = ((a ↦ₛ bs) ∗ (F ∗ Q)) := by ac_rfl
  have e2 : (F ∗ ((a ↦ᵣ bs) ∗ Q)) = ((a ↦ᵣ bs) ∗ (F ∗ Q)) := by ac_rfl
  rw [e1] at h
  rw [e2]
  exact Satisfies.pointsToBytes_to_ro h

end SimdJson.Pipeline
