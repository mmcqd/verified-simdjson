import Arm64.Trusted.ISA.Semantics

/-!
# Register-Frame Predicates Shared by the Block Proofs

"These registers are unchanged between state `s` and state `sf`", over explicit register
lists. Every block proof states its frame with these, so frames from different blocks compose
without bridging lemmas.
-/

namespace SimdJson.Proofs.Stage1Frame

open Arm64

/-- Every general-purpose register in `rs` has the same value in `sf` as in `s`. -/
def GprsEq (rs : List Reg) (s sf : State) : Prop := ∀ r ∈ rs, sf.readReg64 r = s.readReg64 r

/-- Every SIMD register in `is` has the same 128-bit value in `sf` as in `s`. -/
def VregsEq (is : List (BitVec 5)) (s sf : State) : Prop :=
  ∀ i ∈ is, sf.readVReg128 i = s.readVReg128 i

theorem GprsEq.refl (rs : List Reg) (s : State) : GprsEq rs s s := fun _ _ => rfl

theorem GprsEq.trans {rs : List Reg} {s t u : State} (h1 : GprsEq rs s t) (h2 : GprsEq rs t u) :
    GprsEq rs s u := fun r hr => (h2 r hr).trans (h1 r hr)

theorem GprsEq.mono {rs rs' : List Reg} {s t : State} (h : GprsEq rs s t)
    (hsub : ∀ r ∈ rs', r ∈ rs) : GprsEq rs' s t := fun r hr => h r (hsub r hr)

theorem VregsEq.refl (is : List (BitVec 5)) (s : State) : VregsEq is s s := fun _ _ => rfl

theorem VregsEq.trans {is : List (BitVec 5)} {s t u : State} (h1 : VregsEq is s t)
    (h2 : VregsEq is t u) : VregsEq is s u := fun i hi => (h2 i hi).trans (h1 i hi)

theorem VregsEq.mono {is is' : List (BitVec 5)} {s t : State} (h : VregsEq is s t)
    (hsub : ∀ i ∈ is', i ∈ is) : VregsEq is' s t := fun i hi => h i (hsub i hi)

end SimdJson.Proofs.Stage1Frame
