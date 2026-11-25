import SimdJson.Format.Tape
/-!
Test driver for the statement of the Stage 2 theorem (`SimdJson.Format.Stage2Correct`): does the
kernel's actual output satisfy it?

  lake env lean --run scripts/spec/TapeFormatCheck.lean LISTFILE [show]

Each line of `LISTFILE` is `INPUT TAPE STRBUF` (the kernel accepted `INPUT` and wrote these two
files: the tape as little-endian 64-bit words, exactly as many as it returned, and the string
buffer), or `INPUT - -` (the kernel returned -1). Prints one line per entry:

  VERDICT [detail]

* `VERDICT` compares the kernel with `(parseJson input).bind toDom`: `OK`, or one of
  `ACCEPTS_SPEC_REJECTS`, `REJECTS_SPEC_ACCEPTS`, `NO_DECODE`, `DIFFERENT`.
* `show`: append ` SPEC=<rendering of the expected value, or none>` to every line (the Python
  script compares it with an independent oracle on the number fuzz).
* `EXECDIFF` (in place of the detail) if the fast conversion used here disagrees with the
  specification's `decimalToBinary64` on some number of the input with `|exponent| ≤ 2000`.

`decimalToBinary64` computes `10^|exponent|`, which is hopeless for `1e-99999999999`, so it runs
as `decimalToBinary64Exec` (the same function with two shortcuts for exponents that are out of
range anyway; see `Format/Tape.lean`). The driver cross-checks that substitution against the
specification's definition on every number whose exponent is small enough to compute.
-/
open SimdJson.Spec SimdJson.Format

/-! ## Canonical rendering, for comparison and messages -/

def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!]

def renderBytes (s : List UInt8) : String := "\"" ++ String.join (s.map hexByte) ++ "\""

def renderNumber : DomNumber → String
  | .int v => s!"l{v}"
  | .uint v => s!"u{v}"
  | .double b => s!"d{String.ofList (Nat.toDigits 16 b.toNat)}"

partial def render : DomValue → String
  | .null => "n"
  | .bool b => if b then "t" else "f"
  | .number n => renderNumber n
  | .string s => renderBytes s
  | .array vs => "[" ++ ",".intercalate (vs.map render) ++ "]"
  | .object ms => "{" ++ ",".intercalate (ms.map fun (k, v) => renderBytes k ++ ":" ++ render v) ++ "}"

/-! ## Cross-check of the fast number conversion

`decimalToBinary64` runs as `decimalToBinary64Exec` (`implemented_by`, see `Format/Tape.lean`).
`referenceBinary64` below is the specification's definition again, word for word, without that
substitution, so the two can be compared wherever the unclamped one is cheap. -/

def referenceBinary64 (negative : Bool) (mantissa : Nat) (exponent : Int) : Option UInt64 :=
  let sign : Nat := if negative then 2 ^ 63 else 0
  if mantissa == 0 then some (UInt64.ofNat sign)
  else
    (binary64Bits (mantissa * 10 ^ exponent.toNat) (10 ^ (-exponent).toNat)).map
      (fun bits => UInt64.ofNat (sign + bits))

partial def numbers : Json → List JsonNumber
  | .number n => [n]
  | .array vs => vs.flatMap numbers
  | .object ms => ms.flatMap (fun (_, v) => numbers v)
  | _ => []

/-- `decimalToBinary64Exec` agrees with `decimalToBinary64` on `n` (when the latter is cheap). -/
def execAgrees (n : JsonNumber) : Bool :=
  n.exponent.natAbs > 2000 ||
    decimalToBinary64Exec n.negative n.mantissa n.exponent ==
      referenceBinary64 n.negative n.mantissa n.exponent

def wordsOfBytes (b : ByteArray) : Array UInt64 := Id.run do
  let mut out : Array UInt64 := #[]
  for i in [:b.size / 8] do
    let mut w : UInt64 := 0
    for k in [:8] do
      w := w ||| ((b.get! (8 * i + k)).toUInt64 <<< (8 * k).toUInt64)
    out := out.push w
  return out

def verdict (expected : Option DomValue) (decoded : Option (Option DomValue)) : String :=
  match expected, decoded with
  | none, none => "OK"
  | none, some _ => "ACCEPTS_SPEC_REJECTS"
  | some _, none => "REJECTS_SPEC_ACCEPTS"
  | some _, some none => "NO_DECODE"
  | some a, some (some b) => if render a == render b then "OK" else "DIFFERENT"

def main (args : List String) : IO Unit := do
  let list ← IO.FS.readFile args.head!
  let showSpec := args.drop 1 == ["show"]
  let out ← IO.getStdout
  for line in list.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn " " with
    | [inputPath, tapePath, strbufPath] =>
      let input ← IO.FS.readBinFile inputPath
      let parsed := parseJson input
      let expected := parsed.bind toDom
      let nums := (parsed.map numbers).getD []
      let execOk := nums.all execAgrees
      let decoded : Option (Option DomValue) ←
        if tapePath == "-" then pure none
        else do
          let tape ← IO.FS.readBinFile tapePath
          let strbuf ← IO.FS.readBinFile strbufPath
          pure (some (decodeTape { words := wordsOfBytes tape, strbuf }))
      let e := verdict expected decoded
      let detail :=
        if !execOk then " EXECDIFF"
        else if e == "DIFFERENT" || e == "ACCEPTS_SPEC_REJECTS" then
          match expected, decoded with
          | some a, some (some b) => s!" spec={(render a).take 300} tape={(render b).take 300}"
          | none, some (some b) =>
            s!" parseJson={if parsed.isSome then "some" else "none"} tape={(render b).take 300}"
          | _, _ => ""
        else ""
      let shown :=
        if showSpec then s!" SPEC={match expected with | some v => render v | none => "none"}" else ""
      out.putStrLn s!"{e}{detail}{shown}"
    | _ => out.putStrLn "BADLINE"
