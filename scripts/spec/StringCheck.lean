import SimdJson.Model.Stage2StringBound
/-!
Test driver for the kernel's escape decoding as transcribed in `SimdJson/Model/Stage2String.lean`:
does `SlowStringCorrectStatement` hold?

  lake env lean --run scripts/spec/StringCheck.lean N SEED [LISTFILE …]

For every input (each file named in the list files, one path at the start of each line; and `N`
generated texts of up to 48 bytes over an alphabet rich in quotes, backslashes, `u`, hex digits,
surrogate prefixes and structural characters), for every index entry `j` that is a quote and has
a successor — whether or not it really opens a string — and for both admissible backslash
cursors (the first backslash after the quote, when it lies inside), it compares `slowString`
under three paddings with `unescape` and `firstBackslash`. Prints counts and every counterexample.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def pads : List (List UInt8) :=
  [List.replicate 64 0x20, List.replicate 64 0x22, List.replicate 64 0x5c,
   (List.range 64).map (fun i => "\\u00e9\"\\n".toUTF8.get! (i % 9)),
   (List.range 64).map (fun i => "0aF9\\uD83D\\uDE00".toUTF8.get! (i % 16))]

/-- (cases checked, cases where unescape succeeds, wrong) for one input. -/
def checkInput (input : ByteArray) (name : String) : IO (Nat × Nat × Nat) := do
  let inp := inputOf input
  let mut n := 0
  let mut ok := 0
  let mut bad := 0
  for j in [:inp.idx.size] do
    if j + 1 < inp.idx.size && byte inp inp.idx[j]! == 0x22 then
      let p := inp.idx[j]!
      let q := inp.idx[j + 1]!
      let b := firstBackslash inp p
      if p < b && b < q then
        let want := (unescape (inp.bytes.extract (p + 1) q).toList).map
          (fun (out, c) => (out, c, firstBackslash inp q))
        if want.isSome then ok := ok + 1
        for pad in pads do
          n := n + 1
          let got := slowString inp (bufByte inp pad) p q b
          if got != want then
            bad := bad + 1
            if bad ≤ 5 then IO.println s!"WRONG {name} j={j} p={p} q={q} bs={b}: got {repr got} want {repr want}"
          -- `SlowStringBoundedStatement`: no backslash lookup past `q`
          if !slowSegIn inp (bufByte inp pad) q (2 * inp.bytes.size + 8) (p + 1) (firstBackslash inp b) then
            bad := bad + 1
            if bad ≤ 5 then IO.println s!"LOOKUP PAST THE QUOTE {name} j={j} p={p} q={q} bs={b}"
  pure (n, ok, bad)

def alphabet : Array UInt8 :=
  "\"\"\"\\\\\\\\\\uuu0019aAfFdD8bBcCeEnrt/x, :[]{} \n".toUTF8.data ++ #[0x01, 0xc3, 0xa9]

def main (args : List String) : IO Unit := do
  let n := ((args.head?).bind String.toNat?).getD 20000
  let mut seed := (((args.drop 1).head?).bind String.toNat?).getD 1
  let mut total := (0, 0, 0)
  for lf in args.drop 2 do
    let list ← IO.FS.readFile lf
    for line in list.splitOn "\n" do
      if line.isEmpty then continue
      let path := (line.splitOn " ").head!
      let input ← IO.FS.readBinFile path
      if input.size > 20000 then continue
      let (a, b, c) ← checkInput input path
      total := (total.1 + a, total.2.1 + b, total.2.2 + c)
  IO.println s!"StringCheck files: {total.1} cases, {total.2.1} decodable strings, {total.2.2} WRONG"
  let mut gen := (0, 0, 0)
  for _ in [:n] do
    seed := lcg seed
    let len := 2 + (seed / 2 ^ 20) % 47
    let mut bytes : Array UInt8 := #[]
    for _ in [:len] do
      seed := lcg seed
      -- sometimes a ready-made escape, otherwise one byte of the alphabet
      let r := (seed / 2 ^ 20) % 12
      if r == 0 then
        seed := lcg seed
        let esc := #["\\u00e9", "\\uD83D\\uDE00", "\\uD83D", "\\uDE00", "\\n", "\\\\", "\\\"", "\\u12", "\\uD83Dx", "\\uD800\\u0041", "\\u0000", "\\uFFFF", "\\u07FF\\u0800"]
        bytes := bytes ++ (esc[(seed / 2 ^ 20) % esc.size]!).toUTF8.data
      else
        seed := lcg seed
        bytes := bytes.push (alphabet[(seed / 2 ^ 20) % alphabet.size]!)
    let (a, b, c) ← checkInput ⟨bytes⟩ s!"generated {bytes}"
    gen := (gen.1 + a, gen.2.1 + b, gen.2.2 + c)
  IO.println s!"StringCheck generated: {gen.1} cases, {gen.2.1} decodable strings, {gen.2.2} WRONG"
