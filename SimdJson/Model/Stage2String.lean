import SimdJson.Model.Stage2
import SimdJson.Model.Stage2Number

/-!
# The kernel's escape decoding, as a pure function

A string that contains a backslash is decoded by the loop at `.Lstring_slow` / `.Lu_seg` in
`asm/stage2.S`. The model (`stringAt`, `unescape` in `Model/Stage2.lean`) describes the result
the way the specification does: decode the bytes between the two quotes, fail on a backslash
with nothing after it. The kernel's loop is organised differently, and in one respect is not
obviously the same function:

* it copies the stretch up to the next backslash (found in Stage 1's backslash bitmap), then
  decodes one escape, and repeats until the source cursor reaches the closing quote;
* it reads the escaped character, and the four hex digits of `\uXXXX`, **without first
  comparing with the closing quote**. A backslash as the last byte before the closing quote
  would make it read the quote itself as the escaped character, emit `"`, and step past the end.

That cannot happen, but for a reason that lies in Stage 1, not in this loop: Stage 1 indexes a
quote only if it is not escaped, so the byte before an indexed quote is never an unpaired
backslash; and wherever else the cursor might step over the end, the byte it reads there is not
a valid escape or hex digit. `slowString` transcribes the loop as it is (reading through `rd`,
padding included), and `SlowStringCorrectStatement` says it computes `unescape` whenever the two
ends are consecutive index entries of Stage 1. The machine-code proof then only has to show that
the registers compute `slowString`.

Like the other files in `Model/`, this is an intermediate description, tested against the model
(`scripts/spec/StringCheck.lean`), and not part of any specification.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables

/-- The two bytes at `i` are `\u`. -/
def isBsU (rd : Nat → UInt8) (i : Nat) : Bool := rd i == 0x5c && rd (i + 1) == 0x75

mutual
/-- `.Lu_seg`: the source cursor is at `i`, `b` is the first backslash at or after it (the
    input's length if there is none), `out` the bytes decoded so far and `c` whether a copied
    byte was below `0x20`. Copy up to the backslash or the closing quote `q`, whichever comes
    first; stop at `q` (returning `b`, the kernel's new `x8`), else decode the escape at `i`. -/
def slowSeg (inp : Input) (rd : Nat → UInt8) (q : Nat) :
    Nat → Nat → Nat → List UInt8 → Bool → Option (List UInt8 × Bool × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, i, b, out, c =>
    let e := min b q
    let seg := if i < e then (List.range (e - i)).map (fun k => rd (i + k)) else []
    let i := if i < e then e else i
    let out := out ++ seg
    let c := c || seg.any (· < 0x20)
    if q ≤ i then some (out, c, b)
    else
      let m := escapeMap (rd (i + 1)).toNat
      if 1 < m then
        slowSeg inp rd q fuel (i + 2) (firstBackslash inp (i + 2)) (out ++ [UInt8.ofNat m]) c
      else if m == 0 then none
      else slowU inp rd q fuel i out c

/-- `.Lu_u_loop`: a `\uXXXX` escape at `i` (and, for a high surrogate, the `\uXXXX` that must
    follow). Another `\u` right after it is decoded without going back to `.Lu_seg`. -/
def slowU (inp : Input) (rd : Nat → UInt8) (q : Nat) :
    Nat → Nat → List UInt8 → Bool → Option (List UInt8 × Bool × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, out, c =>
    match hex4 (rd (i + 2)) (rd (i + 3)) (rd (i + 4)) (rd (i + 5)) with
    | none => none
    | some unit =>
      if 0xD800 ≤ unit && unit < 0xE000 then
        if 0xDC00 ≤ unit then none
        else if !isBsU rd (i + 6) then none
        else
          match hex4 (rd (i + 8)) (rd (i + 9)) (rd (i + 10)) (rd (i + 11)) with
          | none => none
          | some low =>
            if 0xDC00 ≤ low && low < 0xE000 then
              let out := out ++ utf8Encode (0x10000 + (unit - 0xD800) * 0x400 + (low - 0xDC00))
              if isBsU rd (i + 12) then slowU inp rd q fuel (i + 12) out c
              else slowSeg inp rd q fuel (i + 12) (firstBackslash inp (i + 12)) out c
            else none
      else
        let out := out ++ utf8Encode unit
        if isBsU rd (i + 6) then slowU inp rd q fuel (i + 6) out c
        else slowSeg inp rd q fuel (i + 6) (firstBackslash inp (i + 6)) out c
end

/-- **The escape path of `.Lstring_slow`** for a string with opening quote at `p` and closing
    quote at `q`, entered with `bs` as the kernel's backslash cursor (`p < bs < q`): the decoded
    bytes, whether a copied byte was a control character, and the new backslash cursor; `none`
    if the kernel rejects the document. -/
def slowString (inp : Input) (rd : Nat → UInt8) (p q bs : Nat) : Option (List UInt8 × Bool × Nat) :=
  slowSeg inp rd q (2 * inp.bytes.size + 8) (p + 1) (firstBackslash inp bs) [] false

/-- **The escape loop computes `unescape`** (to be proved; pure, from the definition of
    `stage1IndexGlobal`). Let index entry `j` be a quote at `p` and the next entry be at `q`,
    and let `bs` lie inside (`p < bs < q`) with no backslash between `p` and `bs`. Then, whatever
    the padding holds, `slowString` returns what `unescape` returns on the bytes between `p` and
    `q`, together with the first backslash at or after `q`. -/
def SlowStringCorrectStatement : Prop :=
  ∀ (input : ByteArray) (pad : List UInt8) (j bs : Nat),
    pad.length = 64 →
    let inp := inputOf input
    ∀ (hj : j + 1 < inp.idx.size),
      byte inp inp.idx[j] = 0x22 →
      inp.idx[j] < bs → bs < inp.idx[j + 1] →
      (∀ i, inp.idx[j] ≤ i → i < bs → byte inp i ≠ 0x5c) →
      slowString inp (bufByte inp pad) inp.idx[j] inp.idx[j + 1] bs =
        (unescape (inp.bytes.extract (inp.idx[j] + 1) inp.idx[j + 1]).toList).map
          (fun (out, c) => (out, c, firstBackslash inp inp.idx[j + 1]))

end SimdJson.Model.Stage2
