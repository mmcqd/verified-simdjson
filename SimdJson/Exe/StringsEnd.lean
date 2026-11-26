import SimdJson.Format.Tape

/-!
# The executable: how much of the string buffer is in use (pure)

The kernels are given a string buffer of `3 * length + 64` bytes and use the front of it: every
string is `[u32 length] [bytes] [0]` at the offset its tape word holds. The program writes only
that front. After Stage 2 it walks the tape once (`.Lexe_used` in `asm/simdjson.S`) and takes
the largest `offset + 4 + length + 1` over the string words; `stringsEnd` below is that walk.

`StringsEndStatement` is what makes this sound: for a tape image that holds a value, the walk
reads only inside the buffer, ends inside the buffer, and the image with the buffer cut off
there holds the same value.

Nothing here is trusted: `decodeOutput` (`Spec.lean`) reads whatever string bytes the output
has, and the theorem says what they decode to. This file is pure, so that
`scripts/spec/ExeCheck.lean` can run the walk against the real program's output.
-/

namespace SimdJson.Exe

open SimdJson.Format

/-- The little-endian 32-bit number in `strbuf[off, off + 4)`; `none` unless those four bytes
    are inside the buffer. -/
def u32At (t : TapeImage) (off : Nat) : Option Nat :=
  match Tape.byte t off, Tape.byte t (off + 1), Tape.byte t (off + 2), Tape.byte t (off + 3) with
  | some b0, some b1, some b2, some b3 => some (b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3)
  | _, _, _, _ => none

/-- The walk, from tape index `i` up to `stop`, with `acc` the largest string end met so far.

    A word tagged `"` is a string at offset `payload`: its length is read from the buffer and
    `offset + 4 + length + 1` is its end. A word tagged `l`, `u` or `d` is a number and the next
    word is its value, which is skipped. Every other word is one entry.

    `none` if a string's length would be read outside the buffer (or the tape is shorter than
    `stop`, or `fuel` runs out: `stop - i` is always enough). -/
def stringsEndFrom (t : TapeImage) (stop : Nat) : Nat → Nat → Nat → Option Nat
  | 0, i, acc => if stop ≤ i then some acc else none
  | fuel + 1, i, acc =>
    if stop ≤ i then some acc
    else
      match t.words[i]? with
      | none => none
      | some w =>
        if Tape.tag w == Tape.tagString then
          match u32At t (Tape.payload w) with
          | none => none
          | some len => stringsEndFrom t stop fuel (i + 1) (max acc (Tape.payload w + 4 + len + 1))
        else if Tape.tag w == Tape.tagInt || Tape.tag w == Tape.tagUInt ||
            Tape.tag w == Tape.tagDouble then
          stringsEndFrom t stop fuel (i + 2) acc
        else stringsEndFrom t stop fuel (i + 1) acc

/-- **Bytes of the string buffer in use**: where the last string ends, `0` if the tape has no
    string. The walk covers the words between the two root words. -/
def stringsEnd (t : TapeImage) : Option Nat :=
  stringsEndFrom t (t.words.size - 1) t.words.size 1 0

/-- **Only the strings in use matter** (to be proved; pure). If a tape image holds a value, then
    the walk succeeds (so it never reads a length outside the buffer), the end it finds is
    inside the buffer, and the image whose string buffer stops there holds the same value.

    The bound on the number of words rules out tapes too long for an index to fit a word's
    payload, where a close word's tag would not be what it was built with; the program's tapes
    have fewer than `2^33` words. -/
def StringsEndStatement : Prop :=
  ∀ (t : TapeImage) (v : DomValue), t.words.size < 2 ^ 56 → t.Holds v →
    ∃ e, stringsEnd t = some e ∧ e ≤ t.strbuf.size ∧
      ({ t with strbuf := t.strbuf.extract 0 e } : TapeImage).Holds v

end SimdJson.Exe
