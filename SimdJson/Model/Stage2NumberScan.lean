import SimdJson.Model.Stage2Number

/-!
# The fast number parser in two phases

`fastScan` (`Model/Stage2Number.lean`) describes the macro `NUMBER` as one function. The machine
code has two phases with a clean cut between them, and its proof is split along it:

1. **the mantissa** (`fastMant`): the NEON code from the handler's entry to the point where the
   digits have been converted and the byte after them has been loaded — labels `50:` (integer),
   `45:`-minus-one (short fraction, just after `ldrb w10, [x12]`) and `49:`-plus-one (long
   fraction);
2. **the tail**: what follows the mantissa (`fastIntTail`, `fastFracTail`, with the inline
   exponent parser `fastExp`).

`fastScan_eq_mant` says the two descriptions are the same function.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec

/-- What the mantissa phase of the fast parser found. `q` is the position of the byte after the
    mantissa's last digit (not yet examined). -/
inductive Mant where
  /-- Not a number: no digit, a leading zero before a digit, or a point with no digit after it. -/
  | fail
  /-- Too long: 19 or more integer digits, a point after 16 or more, or a fraction that does
      not end within the 20 (21 after a leading `0`) bytes the code can convert. -/
  | generic
  /-- Integer digits only, at most 18: their value. -/
  | int (v q : Nat)
  /-- Digits with a point: the value of all the digits, the number `f ≥ 1` of them after the
      point, and whether the long path (more than 15 bytes) was taken. -/
  | frac (long : Bool) (sig f q : Nat)
  deriving DecidableEq, Repr

/-- **The mantissa phase** of the fast parser at `p`, reading the buffer through `rd`. -/
def fastMant (rd : Nat → UInt8) (p : Nat) : Mant :=
  let d := if rd p == 0x2d then p + 1 else p
  let il := digitRun rd d 16
  if il == 16 then
    if rd d == 0x30 then .fail
    else
      let il2 := digitRun rd (d + 16) 16
      if il2 == 16 then .generic
      else if rd (d + 16 + il2) == 0x2e then .generic
      else if 2 < il2 then .generic
      else .int (decVal rd d (16 + il2)) (d + 16 + il2)
  else if il == 0 then .fail
  else if rd d == 0x30 && 1 < il then .fail
  else if rd (d + il) != 0x2e then .int (decVal rd d il) (d + il)
  else
    let fl := digitRun rd (d + il + 1) (15 - il)
    if fl == 15 - il then
      let il2 := digitRun rd (d + 16) 16
      if il2 == 16 then .generic
      else if (if rd d == 0x30 then 21 else 20) < 16 + il2 then .generic
      else
        let f := 16 + il2 - il - 1
        if f == 0 then .fail
        else .frac true (decVal rd d il * 10 ^ f + decVal rd (d + il + 1) f) f (d + 16 + il2)
    else if fl == 0 then .fail
    else .frac false (decVal rd d il * 10 ^ fl + decVal rd (d + il + 1) fl) fl (d + il + 1 + fl)

/-- The tail phase: what the fast parser does with the mantissa. -/
def Mant.tail (rd : Nat → UInt8) : Mant → FastScan
  | .fail => .fail
  | .generic => .generic
  | .int v q => fastIntTail rd v q
  | .frac long sig f q => fastFracTail rd long sig f q

/-- The fast scan is the mantissa phase followed by the tail. -/
theorem fastScan_eq_mant (rd : Nat → UInt8) (p : Nat) :
    fastScan rd p = (fastMant rd p).tail rd := by
  simp only [fastScan, fastMant, apply_ite (Mant.tail rd)]
  simp only [Mant.tail]

/-! ## What the NEON registers hold between the entry and the fraction paths

The entry code loads the 16 bytes at the first digit and computes two things from them that the
later paths reuse; the fraction paths (label `4:`) start from them. -/

/-- The digit values of the 16 bytes at `d` as the code holds them in `v2` (`sub v2, v0, v16`):
    byte `i` is `rd (d + i) - '0'` modulo 256. As a number: byte `i` at bits `8 i`. -/
def digitLanes (rd : Nat → UInt8) (d : Nat) : Nat :=
  (List.range 16).foldr (fun i acc => ((rd (d + i)).toNat + 208) % 256 + 256 * acc) 0

/-- The nibble mask of the 16 bytes at `d` as the code holds it in `x13` (`cmhs`, `shrn #4`,
    `fmov`): nibble `i` is `0` if `rd (d + i)` is a digit and `0xf` otherwise. -/
def nibbleMask (rd : Nat → UInt8) (d : Nat) : Nat :=
  (List.range 16).foldr (fun i acc => (if isDigit (rd (d + i)) then 0 else 15) + 16 * acc) 0

end SimdJson.Model.Stage2
