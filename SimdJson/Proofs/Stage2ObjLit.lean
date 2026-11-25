import SimdJson.Proofs.ObjLit.True
import SimdJson.Proofs.ObjLit.Null
import SimdJson.Proofs.ObjLit.False

/-!
# Stage 2: literals in objects

* `obj_comma_key_spec` (`ObjLit/Comma.lean`): the macro `OBJ_COMMA_KEY` at any site (after a
  scalar member value, with `,` right after it in the text);
* `obj_cont_limit` (`ObjLit/ContLimit.lean`): `.Lobject_continue` with every index entry
  consumed fails;
* `obj_literal : ObjLiteralStatement`: `.Lo_true`, `.Lo_null`, `.Lo_false`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte)

/-- **Literals in objects**: `.Lo_true`, `.Lo_false`, `.Lo_null`. -/
theorem obj_literal (hSlow : StringSlowStatement) : ObjLiteralStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | objValue p0 => ?_
  | _ => simp [objValueOf] at happ
  simp only [objValueOf, List.mem_cons, List.not_mem_nil, or_false] at happ
  rcases happ with h | h | h
  · exact ol_true hSlow base c entry p0 σ d s r hwf h hinv hres hcont
  · exact ol_false hSlow base c entry p0 σ d s r hwf h hinv hres hcont
  · exact ol_null hSlow base c entry p0 σ d s r hwf h hinv hres hcont

end SimdJson.Stage2
