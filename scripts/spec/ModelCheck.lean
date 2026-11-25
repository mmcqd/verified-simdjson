import SimdJson.Model.Stage2
/-!
Test driver for the executable model of Stage 2 (`SimdJson.Model.Stage2.run`): does the real
kernel compute exactly what the model says?

  lake env lean --run scripts/spec/ModelCheck.lean LISTFILE

Each line of `LISTFILE` is `INPUT TAPE STRBUF` (the pipeline accepted `INPUT` and wrote the tape,
as little-endian 64-bit words, and the string buffer) or `INPUT - -` (it returned an error), as
written by `scripts/spec/check_json_spec.py tape …` into `tapelist.txt`. Prints one line per entry:

* `OK`                the kernel rejected and the model fails, or the kernel's tape is word for
                      word the model's and its string buffer starts with the model's bytes;
* `SKIP`              Stage 1 rejects the input (invalid UTF-8 or unclosed string), so Stage 2
                      never runs and the model does not apply;
* `KERNEL_ACCEPTS_MODEL_FAILS`, `KERNEL_REJECTS_MODEL_RUNS`, `TAPE_DIFFERS`, `STRBUF_DIFFERS`.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2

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
      if !isValidUtf8 input || (stage1IndexGlobal input).unclosedString then
        out.putStrLn "SKIP"
      else
        let model := run (inputOf input)
        if tapePath == "-" then
          out.putStrLn (if model.isNone then "OK" else "KERNEL_REJECTS_MODEL_RUNS")
        else
          let tape := wordsOfBytes (← IO.FS.readBinFile tapePath)
          let strbuf ← IO.FS.readBinFile strbufPath
          match model with
          | none => out.putStrLn "KERNEL_ACCEPTS_MODEL_FAILS"
          | some (mtape, mstr) =>
            if mtape != tape then
              let k := (List.range (min mtape.size tape.size)).find? (fun i => mtape[i]! != tape[i]!)
              out.putStrLn s!"TAPE_DIFFERS sizes {mtape.size}/{tape.size} first at {k}"
            else if strbuf.data.extract 0 mstr.size != mstr then out.putStrLn "STRBUF_DIFFERS"
            else out.putStrLn "OK"
    | _ => out.putStrLn "BADLINE"
