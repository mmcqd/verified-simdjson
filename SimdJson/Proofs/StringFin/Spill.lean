import SimdJson.Proofs.StringLoop.LoopU
import SimdJson.Proofs.Stage2StringSlow

/-!
# `.Lstring_slow`, escape path: the two spill words

`stp x2, x3, [sp, #352]` at the start of the escape path and `ldp x2, x3, [sp, #352]` before
its `ret` go to `u64Buf (fp + 352) 2 d.spill` (`fp = entry.sp - 432`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

theorem sf_u64Buf2 (a : BitVec 64) (f : Nat → BitVec 64) :
    u64Buf a 2 f = (a ↦₆₄ f 0) ∗ ((a + 8#64) ↦₆₄ f 1) ∗ emp := rfl

theorem sf_store_spill0 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (v : BitVec 64) :
    SepStore64 (entry.sp - 432#64 + 352#64) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with spill := fun i => if i = 0 then v else d.spill i }) := by
  unfold LiveMemory FrameMemory
  simp only [sf_u64Buf2, if_pos, Nat.one_ne_zero, if_false]
  exact SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right
    (SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right
    (SepStore64.right (SepStore64.left (SepStore64.left (SepStore64.here rfl))))))))))))

theorem sf_store_spill1 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (v : BitVec 64) :
    SepStore64 (entry.sp - 432#64 + 352#64 + 8#64) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with spill := fun i => if i = 1 then v else d.spill i }) := by
  unfold LiveMemory FrameMemory
  simp only [sf_u64Buf2, if_pos, Nat.zero_ne_one, if_false]
  exact SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right
    (SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.right
    (SepStore64.right (SepStore64.left (SepStore64.right (SepStore64.left (SepStore64.here rfl)))))))))))))

theorem sf_load_spill0 (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    SepLoad64 (entry.sp - 432#64 + 352#64) (LiveMemory base c entry d) (d.spill 0) := by
  unfold LiveMemory FrameMemory
  simp only [sf_u64Buf2]
  exact SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.left (SepLoad64.left (SepLoad64.here rfl))))))))))))

theorem sf_load_spill1 (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    SepLoad64 (entry.sp - 432#64 + 352#64 + 8#64) (LiveMemory base c entry d) (d.spill 1) := by
  unfold LiveMemory FrameMemory
  simp only [sf_u64Buf2]
  exact SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.left (SepLoad64.right (SepLoad64.left (SepLoad64.here rfl)))))))))))))

end SimdJson.Stage2
