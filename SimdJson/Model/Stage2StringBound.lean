import SimdJson.Model.Stage2String

/-!
# The escape loop never looks for a backslash past the closing quote

Besides computing `unescape` (`SlowStringCorrectStatement`), the machine-code proof of the escape
loop needs one more fact about it, which the result alone does not give: **where** the loop
looks things up. Each time the loop needs "the first backslash at or after the cursor"
(`.Lu_find`, `.Lu_find_from`) it reads the bitmap word of the cursor's block and the next one.
The bitmap has one word per 64-byte block of the input plus one more, so the read is inside it
only if the cursor is inside the input. The loop can step the cursor past the closing quote `q`
in principle (after a backslash at `q - 1`, or a `\uXXXX` that straddles `q`); on Stage 1's
output it never does so and then looks again, for the same reason it computes the right value.

`slowSegIn` / `slowUIn` follow `slowSeg` / `slowU` call for call (the decoded bytes do not
influence the control flow, so they are dropped) and check that the cursor of every `slowSeg`
call — every backslash lookup — is at most `q`. `SlowStringBoundedStatement` says the check
succeeds under the hypotheses of `SlowStringCorrectStatement`.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables

mutual
/-- Every cursor at which `slowSeg … fuel i b` and the calls it leads to look up a backslash is
    at most `q`. -/
def slowSegIn (inp : Input) (rd : Nat → UInt8) (q : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, i, b =>
    decide (i ≤ q) &&
      (let e := min b q
       let i := if i < e then e else i
       if q ≤ i then true
       else
         let m := escapeMap (rd (i + 1)).toNat
         if 1 < m then slowSegIn inp rd q fuel (i + 2) (firstBackslash inp (i + 2))
         else if m == 0 then true
         else slowUIn inp rd q fuel i)

/-- The same for `slowU … fuel i`. -/
def slowUIn (inp : Input) (rd : Nat → UInt8) (q : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i =>
    match hex4 (rd (i + 2)) (rd (i + 3)) (rd (i + 4)) (rd (i + 5)) with
    | none => true
    | some unit =>
      if 0xD800 ≤ unit && unit < 0xE000 then
        if 0xDC00 ≤ unit then true
        else if !isBsU rd (i + 6) then true
        else
          match hex4 (rd (i + 8)) (rd (i + 9)) (rd (i + 10)) (rd (i + 11)) with
          | none => true
          | some low =>
            if 0xDC00 ≤ low && low < 0xE000 then
              if isBsU rd (i + 12) then slowUIn inp rd q fuel (i + 12)
              else slowSegIn inp rd q fuel (i + 12) (firstBackslash inp (i + 12))
            else true
      else
        if isBsU rd (i + 6) then slowUIn inp rd q fuel (i + 6)
        else slowSegIn inp rd q fuel (i + 6) (firstBackslash inp (i + 6))
end

/-- **The escape loop's lookups stay inside the string** (to be proved; pure, from the
    definition of `stage1IndexGlobal`): under the hypotheses of `SlowStringCorrectStatement`,
    every backslash lookup of `slowString` is at a cursor at most `q`, the position of the next
    index entry. -/
def SlowStringBoundedStatement : Prop :=
  ∀ (input : ByteArray) (pad : List UInt8) (j bs : Nat),
    pad.length = 64 →
    let inp := inputOf input
    ∀ (hj : j + 1 < inp.idx.size),
      byte inp inp.idx[j] = 0x22 →
      inp.idx[j] < bs → bs < inp.idx[j + 1] →
      (∀ i, inp.idx[j] ≤ i → i < bs → byte inp i ≠ 0x5c) →
      slowSegIn inp (bufByte inp pad) inp.idx[j + 1] (2 * inp.bytes.size + 8) (inp.idx[j] + 1)
        (firstBackslash inp bs) = true

end SimdJson.Model.Stage2
