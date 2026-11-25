import SimdJson.Spec.Json
/-!
Test driver for the Stage 2 reference spec (`SimdJson.Spec.parseJson`).

  lake env lean --run scripts/spec/JsonSpecCheck.lean LISTFILE

`LISTFILE` has one path per line. For each file prints one line: `R` if the spec rejects it, or
`A <depth> <canonical rendering>` if it accepts. The canonical rendering is compared against an
independent parser by `scripts/spec/check_json_spec.py`.
-/
open SimdJson.Spec

def hexByte (b : UInt8) : String :=
  let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

def hexBytes (bs : List UInt8) : String := String.join (bs.map hexByte)

/-- Strip trailing decimal zeros of the mantissa into the exponent; zero is `0e0`. -/
partial def normalize (m : Nat) (e : Int) : Nat × Int :=
  if m == 0 then (0, 0) else if m % 10 == 0 then normalize (m / 10) (e + 1) else (m, e)

def renderNumber (n : JsonNumber) : String :=
  let (m, e) := normalize n.mantissa n.exponent
  s!"#{if n.negative then "-" else "+"}{m}e{e}"

mutual
partial def render : Json → String
  | .null => "n"
  | .bool true => "t"
  | .bool false => "f"
  | .number n => renderNumber n
  | .string s => "\"" ++ hexBytes s ++ "\""
  | .array vs => "[" ++ ",".intercalate (vs.map render) ++ "]"
  | .object ms => "{" ++ ",".intercalate (ms.map fun (k, v) => "\"" ++ hexBytes k ++ "\":" ++ render v) ++ "}"
end

def main (args : List String) : IO Unit := do
  let list ← IO.FS.readFile args.head!
  let out ← IO.getStdout
  for path in list.splitOn "\n" do
    if path.isEmpty then continue
    let bytes ← IO.FS.readBinFile path
    match parseJson bytes with
    | none => out.putStrLn "R"
    | some v => out.putStrLn s!"A {v.depth} {render v}"
