import ProofLib.GenDecodes
import SimdJson.Generated.Stage1Code

/-!
# Shared Program / Fetch Infrastructure for `_simdjson_stage1_lut`

One `WordTree` for `stage1Words` and one fetch lemma over the generated program
`SimdJson.Generated.stage1WordsProgram base`, for block proofs to share. Each block proof
generates the decode equations for its own offset range with
`gen_decodes stage1Tree <prefix> [lo → hi]` and feeds them to `stage1_fetch`.
-/

namespace SimdJson.Proofs.Stage1Prog

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

/-- Balanced `WordTree` for `stage1Words` (O(log n) reflective fetch). -/
def stage1Tree : WordTree := WordTree.ofWords stage1Words

theorem stage1WordsProgram_code_eq (base : BitVec 64) :
    (stage1WordsProgram base).code = stage1Tree.toBytes := by rfl_kernel

theorem stage1Tree_size : stage1Tree.checkSize? = some 1230 := by rfl_kernel

/-- Fetching from `stage1WordsProgram base` at `base + off`, given the decode equation for
    `off` produced by `gen_decodes stage1Tree …`. -/
theorem stage1_fetch (base : BitVec 64) {off : Nat} {inst : Instr}
    (h : stage1Tree.fetchDecodeAt off = some inst) (hoff : off < 2 ^ 64 := by decide) :
    (stage1WordsProgram base).fetch (base + BitVec.ofNat 64 off) = some inst :=
  fetch_of_wordTree (prog := stage1WordsProgram base) 1230 (stage1WordsProgram_code_eq base)
    stage1Tree_size h hoff

end SimdJson.Proofs.Stage1Prog
