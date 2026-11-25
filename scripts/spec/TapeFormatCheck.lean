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

`decimalToBinary64` computes `10^|exponent|`, which is hopeless for `1e-99999999999`, so the
driver converts numbers with `decimalToBinary64Exec` below: the same function with two shortcuts
for exponents that are out of range anyway. It is cross-checked against the specification on
every number whose exponent is small enough to compute.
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

/-! ## The specification's number conversion, executable on huge exponents

With `D` the number of digits of the non-zero mantissa, `10^(D-1) ≤ mantissa < 10^D`:
* `exponent + D - 1 ≥ 309`: the value is `≥ 10^309 > DBL_MAX`, so it rounds to infinity;
* `exponent + D ≤ -324`: the value is `< 10^-324 < 2^-1075` (half the least subnormal), so it
  rounds to (signed) zero.
Otherwise `|exponent| ≤ 324 + D`, small enough to compute. -/

/-- Number of decimal digits of `m > 0`. -/
def decimalDigits (m : Nat) : Nat := (Nat.toDigits 10 m).length

/-- `decimalToBinary64`, with the out-of-range shortcuts. -/
def decimalToBinary64Exec (negative : Bool) (mantissa : Nat) (exponent : Int) : Option UInt64 :=
  let d : Int := decimalDigits mantissa
  if mantissa == 0 then decimalToBinary64 negative 0 0
  else if exponent + d - 1 ≥ 309 then none
  else if exponent + d ≤ -324 then decimalToBinary64 negative 0 0
  else decimalToBinary64 negative mantissa exponent

/-- `toDomNumber` via `decimalToBinary64Exec`. -/
def toDomNumberExec (n : JsonNumber) : Option DomNumber :=
  if n.integral then toDomNumber n
  else (decimalToBinary64Exec n.negative n.mantissa n.exponent).map .double

partial def numbers : Json → List JsonNumber
  | .number n => [n]
  | .array vs => vs.flatMap numbers
  | .object ms => ms.flatMap (fun (_, v) => numbers v)
  | _ => []

/-- `decimalToBinary64Exec` agrees with `decimalToBinary64` on `n` (when the latter is cheap). -/
def execAgrees (n : JsonNumber) : Bool :=
  n.exponent.natAbs > 2000 ||
    decimalToBinary64Exec n.negative n.mantissa n.exponent ==
      decimalToBinary64 n.negative n.mantissa n.exponent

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
      let expected := parsed.bind (toDomWith toDomNumberExec)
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
