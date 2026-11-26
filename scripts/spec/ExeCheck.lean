import SimdJson.Exe.Statement
import SimdJson.Exe.StringsEnd
/-!
Test driver for the statement of the executable's theorem (`SimdJson.Exe.ExeCorrectStatement`):
does the real program, run on real Linux, do what `SimdJson.Exe.Correct` asks?

  lake env lean --run scripts/spec/ExeCheck.lean OUTDIR [ELF]

`OUTDIR` is what `scripts/exe_check.py` leaves in `build/exe/out`: `list.txt` with one input path
per line, and for the `k`-th input `k.bin` (the program's standard output) and `k.rc` (its exit
status). For every input the driver evaluates `Correct input status stdout` — restated below as
a boolean, comparing values by a canonical rendering because `DomValue` has no decidable
equality; keep it in step with `Exe/Spec.lean` — and prints every failure and a count.

It also checks that the term the theorem is about, `SimdJson.Exe.elf`, is byte for byte the file
`ELF` (default `exe/simdjson`), and that `memoryNeeded` covers what the program allocates
(`allocated`, a transcription of the arithmetic at `_start` in `asm/simdjson.S`) on a spread of
lengths, and the 2,049 MiB the input buffer can reach for an input that is too long.

And it checks the walk that decides how much of the string buffer is written
(`SimdJson.Exe.stringsEnd`, `Exe/StringsEnd.lean`) against the program: on every output, the
walk over the tape and the string bytes written must succeed and end exactly where the output
ends, and cutting the buffer there must not change the value (`StringsEndStatement`, on real
data).

The inputs must be small: `parseJson` is the byte-at-a-time reference.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Exe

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

/-- `Correct input exitCode stdout`, as a boolean. -/
def correctB (input : ByteArray) (exitCode : Nat) (stdout : ByteArray) : Bool :=
  if inputLimit ≤ input.size then exitCode == 2 && stdout.size == 0
  else
    match (parseJson input).bind toDom with
    | some value =>
      exitCode == 0 &&
        (match decodeOutput stdout with
         | some got => render got == render value
         | none => false)
    | none => exitCode == 1 && stdout.size == 0

/-- The tape image in an output of the right form (as `decodeOutput` builds it). -/
def imageOf (out : ByteArray) : Option TapeImage :=
  if out.size < 16 then none
  else
    let nwords := u64le out 0
    let nstr := u64le out 8
    if out.size ≠ 16 + 8 * nwords + nstr then none
    else some
      { words := (Array.range nwords).map (fun i => UInt64.ofNat (u64le out (16 + 8 * i)))
        strbuf := out.extract (16 + 8 * nwords) out.size }

/-- The walk on a real output: it ends exactly at the end of the string bytes written, and the
    image cut there (the same image, then) and the image with junk appended decode alike. -/
def stringsEndB (out : ByteArray) : Bool :=
  match imageOf out with
  | none => false
  | some t =>
    let padded : TapeImage := { t with strbuf := t.strbuf ++ ByteArray.mk #[0xff, 0x22, 0x00, 0x01, 0xff, 0xff, 0xff, 0xff, 0x7f] }
    stringsEnd t == some t.strbuf.size &&
    stringsEnd padded == some t.strbuf.size &&
    (match decodeTape t, decodeTape padded,
        decodeTape { padded with strbuf := padded.strbuf.extract 0 t.strbuf.size } with
     | some a, some b, some c => render a == render b && render a == render c
     | _, _, _ => false)

/-- Bytes the program takes from the system for an input of `n < 2^31` bytes, as the model's
    `read` delivers it (everything asked for, up to the end of the input): the input buffer,
    which grows by 1 MiB whenever fewer than 64 bytes would remain after the input, and the work
    area, rounded up to a page. -/
def allocated (n : Nat) : Nat :=
  let buffer := 2 ^ 20 * ((n + 64) / 2 ^ 20 + 1)
  let work := 23 * n + 8 * (n / 64) + 224
  buffer + (work + 4095) / 4096 * 4096

def main (args : List String) : IO UInt32 := do
  let dir := args.head!
  let elfPath := (args.drop 1).head?.getD "exe/simdjson"
  let mut bad := 0
  -- the term is the file
  let file ← IO.FS.readBinFile elfPath
  if (toByteArray elf).data != file.data then
    bad := bad + 1
    IO.println s!"ELF MISMATCH: SimdJson.Exe.elf is not the contents of {elfPath}"
  -- the memory bound
  let mut lengths : List Nat := [0, 1, 63, 64, 65, 4095, 4096, 2 ^ 20 - 65, 2 ^ 20 - 64, 2 ^ 20 - 63,
    2 ^ 20, 2 ^ 21 - 64, 2 ^ 31 - 2 ^ 20 - 64, 2 ^ 31 - 2 ^ 20 - 63, 2 ^ 31 - 65, 2 ^ 31 - 1]
  let mut seed := 12345
  for _ in [:20000] do
    seed := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
    lengths := (seed / 2 ^ 16 % 2 ^ 31) :: (seed / 2 ^ 40 % 2 ^ 22) :: lengths
  for n in lengths do
    if memoryNeeded n < allocated n then
      bad := bad + 1
      IO.println s!"MEMORY BOUND TOO SMALL at n = {n}: needs {allocated n}, bound {memoryNeeded n}"
  -- an input of 2 GiB or more: the buffer reaches 2049 MiB at most, and then the program exits
  for n in [2 ^ 31, 2 ^ 31 + 1, 2 ^ 31 + 2 ^ 20 - 65, 2 ^ 31 + 2 ^ 20 - 64, 2 ^ 31 + 2 ^ 20, 2 ^ 40] do
    if memoryNeeded n < 2049 * 2 ^ 20 then
      bad := bad + 1
      IO.println s!"MEMORY BOUND TOO SMALL at n = {n} (too large): bound {memoryNeeded n}"
  -- the program's behaviour
  let list ← IO.FS.readFile s!"{dir}/list.txt"
  let mut k := 0
  let mut counts := #[0, 0, 0]
  for line in list.splitOn "\n" do
    if line.isEmpty then continue
    let input ← IO.FS.readBinFile line
    let stdout ← IO.FS.readBinFile s!"{dir}/{k}.bin"
    let rc := ((← IO.FS.readFile s!"{dir}/{k}.rc").trimAscii.toString.toNat?).getD 999
    if rc < 3 then counts := counts.modify rc (· + 1)
    if !correctB input rc stdout then
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"WRONG {line}: exit {rc}, {stdout.size} bytes of output"
    if rc == 0 && !stringsEndB stdout then
      bad := bad + 1
      if bad ≤ 20 then IO.println s!"STRINGS END WRONG {line}: {stdout.size} bytes of output"
    k := k + 1
  IO.println s!"ExeCheck: {k} runs (exit 0/1/2: {counts}), {lengths.length} lengths, {bad} failures"
  return (if bad == 0 then 0 else 1)
