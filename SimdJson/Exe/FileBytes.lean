import Lean
import Arm64.Trusted.Surface.IncludeBytes

/-!
# `chunked_file_bytes%`: a file's bytes as a term the kernel can check

The machine model's `file_bytes% "path" sha256 "<hex>"` splices a file into a single list
literal, which is as deeply nested as the file is long; the kernel gives up on the 61,440 bytes
of `exe/simdjson` ("deep recursion"). `chunked_file_bytes%` is the same elaborator (same path
resolution, same SHA-256 check by `sha256sum`) producing `List.flatten` of literals of 4,096
bytes each (the model's own `IncludeBytes.toChunkedListExpr`), which is the same list.

Nothing here is trusted beyond what any definition is: the theorem is about the term this
produces. That the term is the file is checked again at run time by `scripts/spec/ExeCheck.lean`.
-/

namespace SimdJson.Exe

open Lean Elab Term

/-- `chunked_file_bytes% "path" sha256 "<64 hex digits>"`: the bytes of the file (path relative
    to the current Lean file), as a `List (BitVec 8)`, after checking its SHA-256 digest. -/
syntax (name := chunkedFileBytes) "chunked_file_bytes% " str ident str : term

@[term_elab chunkedFileBytes]
def elabChunkedFileBytes : TermElab := fun stx _ => do
  match stx with
  | `(chunked_file_bytes% $p:str $kw:ident $h:str) =>
    if kw.getId != `sha256 then
      throwErrorAt kw "chunked_file_bytes%: expected 'sha256'"
    let path : System.FilePath := p.getString
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let resolved := if path.isAbsolute then path else dir / path
    let bytes ← IO.FS.readBinFile resolved
    let out ← IO.Process.output { cmd := "sha256sum", args := #[resolved.toString] }
    let actual := ((out.stdout.splitOn " ").headD "").trimAscii.toString
    if out.exitCode != 0 || actual != h.getString.toLower then
      throwError "chunked_file_bytes%: {resolved}: sha256 mismatch (expected {h.getString}, got {actual})"
    return Arm64.IncludeBytes.toChunkedListExpr bytes
  | _ => throwUnsupportedSyntax

end SimdJson.Exe
