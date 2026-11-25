import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the 2,480 stack bytes as `FrameMemory`'s pieces

At entry the stack region of `WritableMemory` holds arbitrary bytes. `st_stack_exists` cuts any
2,480-byte list into `FrameMemory`'s pieces (with arbitrary words where the prologue will store),
and `st_stack_join` is the separation-logic equation between the pieces and the byte region.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)

/-- The stack bytes, piece by piece (`FrameMemory`'s layout, every stored piece as words). -/
def st_stackList (low : List (BitVec 8)) (fA : Nat → BitVec 64) (gapA : List (BitVec 8))
    (fB : Nat → BitVec 64) (gapB : List (BitVec 8)) (fS fSp fM : Nat → BitVec 64) :
    List (BitVec 8) :=
  low ++ (u64Bytes 9 fA ++ (gapA ++ (u64Bytes 9 fB ++ (gapB ++ (u64Bytes 12 fS ++
    (u64Bytes 2 fSp ++ u64Bytes 8 fM))))))

/-- The same pieces as separate assertions, addressed from `fp = sp - 432`. -/
def st_stackCells (fp : BitVec 64) (low : List (BitVec 8)) (fA : Nat → BitVec 64)
    (gapA : List (BitVec 8)) (fB : Nat → BitVec 64) (gapB : List (BitVec 8))
    (fS fSp fM : Nat → BitVec 64) : SepProp :=
  ((fp - 2048#64) ↦ₛ low) ∗ u64Buf fp 9 fA ∗ ((fp + 72#64) ↦ₛ gapA) ∗
  u64Buf (fp + 128#64) 9 fB ∗ ((fp + 200#64) ↦ₛ gapB) ∗ u64Buf (fp + 256#64) 12 fS ∗
  u64Buf (fp + 352#64) 2 fSp ∗ u64Buf (fp + 368#64) 8 fM

theorem st_stack_join (sp : BitVec 64) (low : List (BitVec 8)) (fA : Nat → BitVec 64)
    (gapA : List (BitVec 8)) (fB : Nat → BitVec 64) (gapB : List (BitVec 8))
    (fS fSp fM : Nat → BitVec 64)
    (hl : low.length = 2048) (hA : gapA.length = 56) (hB : gapB.length = 56) :
    st_stackCells (sp - 432#64) low fA gapA fB gapB fS fSp fM =
      ((sp - BitVec.ofNat 64 stackBytes) ↦ₛ st_stackList low fA gapA fB gapB fS fSp fM) := by
  unfold st_stackCells st_stackList
  simp only [u64Buf_eq_bytes]
  rw [pointsToBytes_append_len _ low _ 2048 hl,
    pointsToBytes_append_len _ (u64Bytes 9 fA) _ 72 (by simp),
    pointsToBytes_append_len _ gapA _ 56 hA,
    pointsToBytes_append_len _ (u64Bytes 9 fB) _ 72 (by simp),
    pointsToBytes_append_len _ gapB _ 56 hB,
    pointsToBytes_append_len _ (u64Bytes 12 fS) _ 96 (by simp),
    pointsToBytes_append_len _ (u64Bytes 2 fSp) _ 16 (by simp)]
  have e0 : sp - 432#64 - 2048#64 = sp - BitVec.ofNat 64 stackBytes := by
    simp only [stackBytes]; bv_omega
  have e1 : sp - BitVec.ofNat 64 stackBytes + BitVec.ofNat 64 2048 = sp - 432#64 := by
    simp only [stackBytes]; bv_omega
  rw [e0, e1]
  have e2 : sp - 432#64 + BitVec.ofNat 64 72 + BitVec.ofNat 64 56 = sp - 432#64 + 128#64 := by
    bv_omega
  have e3 : sp - 432#64 + 128#64 + BitVec.ofNat 64 72 = sp - 432#64 + 200#64 := by bv_omega
  have e4 : sp - 432#64 + 200#64 + BitVec.ofNat 64 56 = sp - 432#64 + 256#64 := by bv_omega
  have e5 : sp - 432#64 + 256#64 + BitVec.ofNat 64 96 = sp - 432#64 + 352#64 := by bv_omega
  have e6 : sp - 432#64 + 352#64 + BitVec.ofNat 64 16 = sp - 432#64 + 368#64 := by bv_omega
  have e7 : sp - 432#64 + BitVec.ofNat 64 72 = sp - 432#64 + 72#64 := rfl
  rw [e2, e3, e4, e5, e6, e7]

/-- Every list of `8 n` bytes is the image of `n` words. -/
theorem st_u64Bytes_exists (n : Nat) : ∀ (L : List (BitVec 8)), L.length = 8 * n →
    ∃ f : Nat → BitVec 64, L = u64Bytes n f := by
  induction n with
  | zero => intro L h; exact ⟨fun _ => 0, by cases L <;> simp_all [u64Bytes]⟩
  | succ n ih =>
    intro L h
    have h0 : (L.take 8).length = 8 := by simp [h]; omega
    have h1 : (L.drop 8).length = 8 * n := by simp [h]; omega
    obtain ⟨v, hv⟩ := exists_unpack64_of_length_8 h0
    obtain ⟨g, hg⟩ := ih _ h1
    refine ⟨fun i => if i = 0 then v else g (i - 1), ?_⟩
    rw [u64Bytes_succ]
    simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    rw [← hv, ← hg, List.take_append_drop]

theorem st_td (L : List (BitVec 8)) (a k b : Nat) (h : a + k = b) :
    (L.drop a).take k ++ L.drop b = L.drop a := by
  subst h
  rw [show L.drop (a + k) = (L.drop a).drop k by simp [List.drop_drop], List.take_append_drop]

theorem st_stack_exists (L : List (BitVec 8)) (h : L.length = stackBytes) :
    ∃ (low : List (BitVec 8)) (fA : Nat → BitVec 64) (gapA : List (BitVec 8))
      (fB : Nat → BitVec 64) (gapB : List (BitVec 8)) (fS fSp fM : Nat → BitVec 64),
      low.length = 2048 ∧ gapA.length = 56 ∧ gapB.length = 56 ∧
      L = st_stackList low fA gapA fB gapB fS fSp fM := by
  simp only [stackBytes] at h
  have cut : ∀ (M : List (BitVec 8)) (k : Nat), M = M.take k ++ M.drop k :=
    fun M k => (List.take_append_drop k M).symm
  obtain ⟨fA, hA⟩ := st_u64Bytes_exists 9 ((L.drop 2048).take 72) (by simp [h])
  obtain ⟨fB, hB⟩ := st_u64Bytes_exists 9 ((L.drop 2176).take 72) (by simp [h])
  obtain ⟨fS, hS⟩ := st_u64Bytes_exists 12 ((L.drop 2304).take 96) (by simp [h])
  obtain ⟨fSp, hSp⟩ := st_u64Bytes_exists 2 ((L.drop 2400).take 16) (by simp [h])
  obtain ⟨fM, hM⟩ := st_u64Bytes_exists 8 (L.drop 2416) (by simp [h])
  refine ⟨L.take 2048, fA, (L.drop 2120).take 56, fB, (L.drop 2248).take 56, fS, fSp, fM,
    by simp [h], by simp [h], by simp [h], ?_⟩
  unfold st_stackList
  rw [← hA, ← hB, ← hS, ← hSp, ← hM]
  rw [st_td L 2400 16 2416 rfl, st_td L 2304 96 2400 rfl, st_td L 2248 56 2304 rfl,
    st_td L 2176 72 2248 rfl, st_td L 2120 56 2176 rfl, st_td L 2048 72 2120 rfl,
    List.take_append_drop]

/-- The mask block `[fp + 368, fp + 432)` as words. -/
def st_maskW (i : Nat) : BitVec 64 := if i < 4 then 0#64 else 0x2020202020202020#64

theorem st_maskW_bytes :
    u64Bytes 8 st_maskW = List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8 := by
  decide

theorem st_stackImage (base : BitVec 64) (entry : State) (d : Data) :
    stackImage base entry d = st_stackList d.low (fun cls => base + arrHandler cls) d.gapA
      (fun cls => base + objHandler cls) d.gapB (savedReg entry) d.spill st_maskW := by
  rw [stackImage, st_stackList, st_maskW_bytes]

end SimdJson.Stage2
