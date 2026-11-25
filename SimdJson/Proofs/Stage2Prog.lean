import ProofLib.GenDecodes
import SimdJson.Generated.Stage2Code

/-!
# Shared Program / Fetch Infrastructure for `_simdjson_stage2`

One `WordTree` for `stage2Words` (the 2540 instruction words extracted from the assembled
`asm/stage2.S`) and one fetch lemma over the generated program
`SimdJson.Generated.stage2WordsProgram base`, for block proofs to share. Each block proof
generates the decode equations for its own offset range with
`gen_decodes stage2Tree <prefix> [lo → hi]` and feeds them to `stage2_fetch`.
-/

namespace SimdJson.Proofs.Stage2Prog

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

/-- Balanced `WordTree` for `stage2Words` (O(log n) reflective fetch). -/
def stage2Tree : WordTree := WordTree.ofWords stage2Words

set_option maxRecDepth 1000000 in
theorem stage2WordsProgram_code_eq (base : BitVec 64) :
    (stage2WordsProgram base).code = stage2Tree.toBytes := by rfl_kernel

set_option maxRecDepth 1000000 in
theorem stage2Tree_size : stage2Tree.checkSize? = some 2540 := by rfl_kernel

/-- Fetching from `stage2WordsProgram base` at `base + off`, given the decode equation for
    `off` produced by `gen_decodes stage2Tree …`. -/
theorem stage2_fetch (base : BitVec 64) {off : Nat} {inst : Instr}
    (h : stage2Tree.fetchDecodeAt off = some inst) (hoff : off < 2 ^ 64 := by decide) :
    (stage2WordsProgram base).fetch (base + BitVec.ofNat 64 off) = some inst :=
  fetch_of_wordTree (prog := stage2WordsProgram base) 2540 (stage2WordsProgram_code_eq base)
    stage2Tree_size h hoff

end SimdJson.Proofs.Stage2Prog
