import SimdJson.Format.Print
import SimdJson.Exe.Spec
/-!
Test driver for the round trip through `printJson` (`Format/Print.lean`, `PrintStatement` in
`Exe/Headline.lean`): for generated well-formed values `v`, is
`(parseJson (printJson v)).bind toDom = some v`?

  lake env lean --run scripts/spec/PrintCheck.lean [N] [SEED] [OUTDIR] [EXEOUT]

Values are generated with every kind of number at its edges (integers around `±2^63` and `2^64`,
doubles with random bits, subnormals, both zeros, the largest double), strings of random Unicode
scalar values including control characters, quotation marks, backslashes and characters outside
the BMP, and nested arrays and objects. Values are compared by a canonical rendering. With
`OUTDIR`, each text is also written to `OUTDIR/p<k>.json` and their paths to `OUTDIR/list.txt`,
so that the real executable can be run on them (`scripts/exe_check.py --run-only OUTDIR/list.txt`).
With `EXEOUT` (the directory that run leaves: `k.rc`, `k.bin`), the driver also checks the round
trip through the real program (`RoundTripStatement`): exit status 0 and
`decodeOutput stdout = some v`.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Exe

abbrev Gen := StateM Nat

instance : Inhabited DomNumber := ⟨.int 0⟩

def rnd (n : Nat) : Gen Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  pure ((s / 2 ^ 16) % (max n 1))

def rnd64 : Gen Nat := do pure ((← rnd (2 ^ 32)) * 2 ^ 32 + (← rnd (2 ^ 32)))

def genScalar : Gen Nat := do
  match ← rnd 8 with
  | 0 => rnd 0x20                                   -- control characters
  | 1 => pure ([0x22, 0x5C, 0x2F, 0x7F, 0x20][(← rnd 5)]!)
  | 2 | 3 => do pure (0x20 + (← rnd 0x5F))
  | 4 => do pure (0x80 + (← rnd 0x780))
  | 5 => do
    let c := 0x800 + (← rnd 0xF800)
    pure (if 0xD800 ≤ c && c < 0xE000 then c - 0x800 else c)
  | 6 => do pure (0x10000 + (← rnd 0x100000))
  | _ => pure ([0, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF][(← rnd 8)]!)

def genString : Gen (List UInt8) := do
  let mut out : List UInt8 := []
  for _ in [:(← rnd 12)] do
    out := out ++ utf8Encode (← genScalar)
  pure out

def genNumber : Gen DomNumber := do
  match ← rnd 10 with
  | 0 => do pure (.int ((← rnd 2000 : Nat) - 1000))
  | 1 => do pure (.int ((← rnd64 : Nat) % 2 ^ 63))
  | 2 => do pure (.int (-(((← rnd64) % 2 ^ 63 : Nat) : Int) - 1))
  | 3 => pure ([DomNumber.int 0, .int (2 ^ 63 - 1), .int (-(2 ^ 63)), .uint (2 ^ 63), .uint (2 ^ 64 - 1)][(← rnd 5)]!)
  | 4 => do pure (.uint (2 ^ 63 + (← rnd64) % 2 ^ 63))
  | 5 => do                                         -- subnormals and zeros, either sign
    pure (.double (UInt64.ofNat ((← rnd 2) * 2 ^ 63 + (← rnd 3) * (← rnd (2 ^ 52)))))
  | 6 => pure (.double ([0x7fefffffffffffff, 0xffefffffffffffff, 0x0010000000000000, 0x1, 0x8000000000000000,
      0x3ff0000000000000, 0x3fb999999999999a, 0x433fffffffffffff][(← rnd 8)]!))
  | _ => do                                         -- any finite double
    let b ← rnd64
    pure (.double (UInt64.ofNat (if b / 2 ^ 52 % 2 ^ 11 == 0x7ff then b - 2 ^ 52 else b)))

partial def genValue (depth : Nat) : Gen DomValue := do
  match ← rnd (if depth == 0 then 6 else 9) with
  | 0 => pure .null
  | 1 => do pure (.bool ((← rnd 2) == 0))
  | 2 | 3 => do pure (.number (← genNumber))
  | 4 | 5 => do pure (.string (← genString))
  | 6 | 7 => do
    let mut vs := []
    for _ in [:(← rnd 5)] do vs := (← genValue (depth - 1)) :: vs
    pure (.array vs)
  | _ => do
    let mut ms := []
    for _ in [:(← rnd 5)] do ms := ((← genString), (← genValue (depth - 1))) :: ms
    pure (.object ms)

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

def main (args : List String) : IO UInt32 := do
  let n := ((args.head?).bind String.toNat?).getD 2000
  let mut seed := (((args.drop 1).head?).bind String.toNat?).getD 1
  let outDir := (args.drop 2).head?
  let exeOut := (args.drop 3).head?
  let mut exeRuns := 0
  if let some d := outDir then IO.FS.createDirAll d
  let mut bad := 0
  let mut bytes := 0
  for k in [:n] do
    let (v, s) := (genValue 4).run seed
    seed := s
    let text := printJson v
    bytes := bytes + text.size
    if let some d := outDir then IO.FS.writeBinFile s!"{d}/p{k}.json" text
    let back := (parseJson text).bind toDom
    let ok := match back with
      | some w => render w == render v
      | none => false
    if !ok then
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"WRONG value {(render v).take 200}\n  text {(String.fromUTF8? text).getD "?" |>.take 200}\n  back {(back.map render).getD "none" |>.take 200}"
    if let some e := exeOut then
      let rc := ((← IO.FS.readFile s!"{e}/{k}.rc").trimAscii.toString.toNat?).getD 999
      let got := decodeOutput (← IO.FS.readBinFile s!"{e}/{k}.bin")
      exeRuns := exeRuns + 1
      let ok := rc == 0 && (match got with | some w => render w == render v | none => false)
      if !ok then
        bad := bad + 1
        if bad ≤ 10 then IO.println s!"EXE WRONG on value {k}: exit {rc}, decodes to {(got.map render).getD "none" |>.take 200}, expected {(render v).take 200}"
  if let some d := outDir then
    let cwd ← IO.currentDir
    IO.FS.writeFile s!"{d}/list.txt" (String.join ((List.range n).map fun k => s!"{cwd}/{d}/p{k}.json\n"))
  IO.println s!"PrintCheck: {n} values, {bytes} bytes of text, {exeRuns} runs of the executable, {bad} failures"
  return (if bad == 0 then 0 else 1)
