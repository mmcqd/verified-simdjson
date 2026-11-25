import SimdJson.Format.Tape
/-!
Test driver for the tape format (`SimdJson.Format.decodeTape`): does a kernel's actual output
satisfy the statement the Stage 2 theorem will make?

  lake env lean --run scripts/spec/TapeFormatCheck.lean LISTFILE

Each line of `LISTFILE` is `INPUT TAPE STRBUF` (the kernel accepted `INPUT` and wrote these two
files: the tape as little-endian 64-bit words, and the string buffer), or `INPUT - -` (the kernel
rejected `INPUT`). Prints one line per entry: `OK` if `decodeTape` of the kernel's output equals
`parseJson` of the input (both `none` for a rejection), else `MISMATCH ...`.
-/
open SimdJson.Spec SimdJson.Format

mutual
partial def jsonEq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .number a, .number b => decide (a = b)
  | .string a, .string b => a == b
  | .array a, .array b => listEq a b
  | .object a, .object b => membersEq a b
  | _, _ => false
partial def listEq : List Json → List Json → Bool
  | [], [] => true
  | a :: as, b :: bs => jsonEq a b && listEq as bs
  | _, _ => false
partial def membersEq : List (List UInt8 × Json) → List (List UInt8 × Json) → Bool
  | [], [] => true
  | (ka, a) :: as, (kb, b) :: bs => ka == kb && jsonEq a b && membersEq as bs
  | _, _ => false
end

def wordsOfBytes (b : ByteArray) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[]
  for i in [:b.size / 8] do
    let mut w : UInt64 := 0
    for k in [:8] do
      w := w ||| ((b.get! (8 * i + k)).toUInt64 <<< (8 * k).toUInt64)
    out := out.push w
  return out

def main (args : List String) : IO Unit := do
  let list ← IO.FS.readFile args.head!
  let out ← IO.getStdout
  for line in list.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn " " with
    | [inputPath, tapePath, strbufPath] =>
      let input ← IO.FS.readBinFile inputPath
      let spec := parseJson input
      if tapePath == "-" then
        out.putStrLn (if spec.isNone then "OK" else "MISMATCH kernel rejected, spec accepts")
      else
        let tape ← IO.FS.readBinFile tapePath
        let strbuf ← IO.FS.readBinFile strbufPath
        let decoded := decodeTape { words := wordsOfBytes tape, input, strbuf }
        match spec, decoded with
        | some a, some b => out.putStrLn (if jsonEq a b then "OK" else "MISMATCH different values")
        | none, _ => out.putStrLn "MISMATCH kernel accepted, spec rejects"
        | some _, none => out.putStrLn "MISMATCH tape does not decode"
    | _ => out.putStrLn "MISMATCH bad list line"
