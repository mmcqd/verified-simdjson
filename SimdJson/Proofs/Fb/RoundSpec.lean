import SimdJson.Proofs.Fb.Pow5

/-!
# The exact fallback's long division: the contract between its two halves

`.Lfloat_exact_fallback` falls into two parts that are proved separately:

* the **front** (prologue, digit scan, sticky digit and trim, the `sci` bounds, building the big
  integers `N` and `D`): `Fb/Frame.lean` … `Fb/Pow5.lean`, ending at `.Lfb_find_eb` (`0x23d4`)
  with `bigVal N = n · 5^fe` (for `fe ≥ 0`) and `bigVal D = 5^(-fe)` (for `fe < 0`);
* the **long division** (`.Lfb_find_eb` to `.Lfb_pack`), which rounds `N / D · 2^fe` and leaves
  through `.Lfb_emit` with the double's bits in `x14`, or through `.Lfb_fail`.

`FbRoundStatement` is what the second part does, in the vocabulary of the first, so that the
two and the final assembly can be proved independently: it computes `bigRound n fe`
(`Model/Stage2Number.lean`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Model.Stage2 (bigRound)

/-- The registers the long division may write (`x30` by its calls; the callee-saved ones are
    restored from the frame by the exits). -/
def fbRoundWs : List Reg :=
  [.x10, .x11, .x12, .x14, .x15, .x19, .x20, .x21, .x24, .x25, .x26, .x27, .x28, .x30]

/-- **The long division computes `bigRound`.** Entered at `.Lfb_find_eb` (`base + 0x23d4`) with
    the frame at `a = sp`: slot `0` (`[sp + 112]`) holding the sign (`0` or `1`), slot `1`
    (`[sp + 120]`) the decimal exponent `fe`, the buffers `N` (`sp + 160`), `D` (`sp + 512`)
    holding `n · 5^fe.toNat` and `5^(-fe).toNat`, and `T` (`sp + 864`) anything; where `n` has
    at most 769 digits, `-1093 ≤ fe ≤ 309` and the value `n · 10^fe` is below `10^310` (what the
    front part has checked). Then:

    * if `bigRound n fe = some bits`, the code reaches `.Lfb_emit` (`base + 0x2570`) with
      `x14 = (sign << 63) | bits` (through `.Lfb_ret_zero` when the value rounds to zero);
    * if it is `none` (the value rounds to infinity), the code reaches `.Lfb_fail`
      (`base + 0x25a8`);

    in both cases with `sp` and every register outside `fbRoundWs` unchanged, the four slots
    and the three buffers holding whatever the code left there, and the rest of memory (`R`)
    untouched. -/
def FbRoundStatement : Prop :=
  ∀ {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base a : BitVec 64) (sc N D T : Nat → BitVec 64) (R : SepProp) (s : State) (n : Nat)
    (fe : Int),
    s.pc = base + 0x23d4#64 → s.status = .Running → s.sp = a → a &&& 0xf#64 = 0#64 →
    (sc 0 = 0#64 ∨ sc 0 = 1#64) → sc 1 = BitVec.ofInt 64 fe →
    0 < n → n < 10 ^ 769 → -1093 ≤ fe → fe ≤ 309 →
    n * 10 ^ fe.toNat < 10 ^ 310 * 10 ^ (-fe).toNat →
    bigVal N = n * 5 ^ fe.toNat → bigVal D = 5 ^ (-fe).toNat →
    (∀ bits, bigRound n fe = some bits →
      ∀ (t : State) (sc' N' D' T' : Nat → BitVec 64),
        t.pc = base + 0x2570#64 → Keeps fbRoundWs s t → sc' 0 = sc 0 →
        t.readReg64 .x14 = (sc 0 <<< 63) ||| BitVec.ofNat 64 bits →
        SepWP (stage2WordsProgram base) tpc t
          (fbSlotCells a sc' ∗ (u64Buf (a + 160#64) 44 N' ∗ (u64Buf (a + 512#64) 44 D' ∗
            (u64Buf (a + 864#64) 44 T' ∗ R)))) post) →
    (bigRound n fe = none →
      ∀ (t : State) (sc' N' D' T' : Nat → BitVec 64),
        t.pc = base + 0x25a8#64 → Keeps fbRoundWs s t →
        SepWP (stage2WordsProgram base) tpc t
          (fbSlotCells a sc' ∗ (u64Buf (a + 160#64) 44 N' ∗ (u64Buf (a + 512#64) 44 D' ∗
            (u64Buf (a + 864#64) 44 T' ∗ R)))) post) →
    SepWP (stage2WordsProgram base) tpc s
      (fbSlotCells a sc ∗ (u64Buf (a + 160#64) 44 N ∗ (u64Buf (a + 512#64) 44 D ∗
        (u64Buf (a + 864#64) 44 T ∗ R)))) post

end SimdJson.Stage2
