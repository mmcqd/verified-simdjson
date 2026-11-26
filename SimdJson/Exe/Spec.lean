import SimdJson.Format.Tape

/-!
# The executable: what it must do

`exe/simdjson` is a static Linux AArch64 program (source: `asm/simdjson.S`). It reads a text from
standard input, and

* if the text is JSON (RFC 8259, `parseJson`) whose value `simdjson::dom` can represent
  (`toDom`), it writes the parsed value to standard output and exits with status `0`;
* if not, it writes nothing and exits with status `1`;
* if the text is 2 GiB or longer, it writes nothing and exits with status `2`.

The value is written in the kernels' own format, the `simdjson::dom` tape:

    [u64 nwords] [u64 nstr] [nwords tape words] [nstr string-buffer bytes]

(all little-endian). `decodeOutput` below is the rule for reading it; it is `decodeTape`
(`Format/Tape.lean`) behind a 16-byte header. The specification says what the output *decodes
to*, not what its bytes are. (The program writes the string buffer up to the end of its last
string, so `nstr` is the number of bytes the strings occupy.)

This file is pure (no machine model), so that `scripts/spec/ExeCheck.lean` can run it against
the real program's output. The theorem statement is in `Statement.lean`.
-/

namespace SimdJson.Exe

open SimdJson.Spec SimdJson.Format

/-- The little-endian number in the 8 bytes of `b` from offset `off`. -/
def u64le (b : ByteArray) (off : Nat) : Nat :=
  (List.range 8).foldr (fun k acc => (b.get! (off + k)).toNat + 256 * acc) 0

/-- **How to read the program's output.** A 16-byte header gives the number of tape words and
    the number of string-buffer bytes; the words and the bytes follow, and nothing else. The
    result is the value the tape holds (`decodeTape`); `none` if the output is not of this
    form. -/
def decodeOutput (out : ByteArray) : Option DomValue :=
  if out.size < 16 then none
  else
    let nwords := u64le out 0
    let nstr := u64le out 8
    if out.size ≠ 16 + 8 * nwords + nstr then none
    else
      decodeTape
        { words := (Array.range nwords).map (fun i => UInt64.ofNat (u64le out (16 + 8 * i)))
          strbuf := out.extract (16 + 8 * nwords) out.size }

/-- Inputs must be shorter than this: 2 GiB, the kernels' limit (they keep positions in the
    input in signed 32-bit registers). -/
def inputLimit : Nat := 2 ^ 31

/-- **What the program must do** with the text `input`, in terms of its exit status and
    everything it wrote to standard output. -/
def Correct (input : ByteArray) (exitCode : Nat) (stdout : ByteArray) : Prop :=
  if inputLimit ≤ input.size then exitCode = 2 ∧ stdout.size = 0
  else
    match (parseJson input).bind toDom with
    | some value => exitCode = 0 ∧ decodeOutput stdout = some value
    | none => exitCode = 1 ∧ stdout.size = 0

/-- Bytes of memory that are always enough for an input of `n` bytes.

    For an input the program parses (shorter than 2 GiB): 25 bytes per input byte (16 for the
    tape, 4 for the index array, 3 for the string buffer, 1 for the input itself, 1/8 for the
    backslash bitmap, the rest slack) and 2 MiB (the input buffer grows 1 MiB at a time;
    everything is rounded up to whole pages).

    For a longer input, which the program rejects: 2 GiB and 1 MiB, the largest the input buffer
    gets before the program sees that the input is too long. -/
def memoryNeeded (n : Nat) : Nat :=
  if n < inputLimit then 25 * n + 2 ^ 21 else inputLimit + 2 ^ 20

end SimdJson.Exe
