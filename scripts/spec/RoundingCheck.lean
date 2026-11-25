import SimdJson.Spec.Binary64
/-!
Test driver for `SimdJson.Format.RoundingStatement` (`Spec/Binary64.lean`): is what
`decimalToBinary64` returns the nearest double in the sense of `IsNearestEven`, and is `none`
returned exactly from `overflowThreshold` on?

  lake env lean --run scripts/spec/RoundingCheck.lean [N] [SEED]

`IsNearestEven` quantifies over every double; the check compares with the two neighbouring bit
patterns only (the value is increasing in the bit pattern, so they are the candidates). Decimals
come from several families: random digits with exponents of every size, exact doubles, exact
midpoints between adjacent doubles and their neighbours, values around the largest double and the
overflow threshold, around the smallest subnormal, and zeros.
-/
open SimdJson.Format

abbrev Gen := StateM Nat

def rnd (n : Nat) : Gen Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  pure ((s / 2 ^ 16) % (max n 1))

def bigRnd (digits : Nat) : Gen Nat := do
  let mut v := 0
  for _ in [:digits] do
    v := 10 * v + (← rnd 10)
  pure v

/-- A decimal `(mantissa, exponent)` equal to `num · 2^e2` exactly. -/
def exactDecimal (num : Nat) (e2 : Int) : Nat × Int :=
  if 0 ≤ e2 then (num * 2 ^ e2.toNat, 0) else (num * 5 ^ (-e2).toNat, e2)

def sample : Gen (Nat × Int) := do
  match ← rnd 10 with
  | 0 => pure (← bigRnd (1 + (← rnd 25)), ((← rnd 700) : Int) - 350)
  | 1 => pure (← bigRnd (1 + (← rnd 40)), ((← rnd 60) : Int) - 30)
  | 2 => do                                   -- an exact double
    let s := 2 ^ 52 + (← rnd (2 ^ 52))
    pure (exactDecimal s (((← rnd 2098) : Int) - 1074))
  | 3 | 4 => do                               -- a midpoint between adjacent doubles, or next to one
    let s := 2 ^ 52 + (← rnd (2 ^ 52))
    let (m, e) := exactDecimal (2 * s + 1) (((← rnd 2098) : Int) - 1075)
    match ← rnd 3 with
    | 0 => pure (m, e)
    | 1 => pure (m * 1000 + 1, e - 3)
    | _ => pure (m * 1000 - 1, e - 3)
  | 5 => do                                   -- subnormals and their midpoints
    let s := 1 + (← rnd (2 ^ 12))
    let (m, e) := exactDecimal (2 * s + (← rnd 2)) (-1075)
    pure (m * 10 + (← rnd 3) - 1, e - 1)
  | 6 => do                                   -- around the largest double and the threshold
    let (m, e) := exactDecimal (2 ^ 54 - 4 + (← rnd 8)) 970
    pure (m * 10 + (← rnd 3) - 1, e - 1)
  | 7 => do                                   -- around half the smallest subnormal
    let (m, e) := exactDecimal (1 + (← rnd 4)) (-1076)
    pure (m * 10 + (← rnd 3) - 1, e - 1)
  | 8 => pure (0, ((← rnd 800) : Int) - 400)
  | _ => pure (← bigRnd (1 + (← rnd 19)), ((← rnd 40) : Int) + 290)

def finite (bits : Nat) : Bool := bits < 0x7ff * 2 ^ 52

/-- `IsNearestEven x bits`, against the neighbouring bit patterns. -/
def nearestB (x : Rat) (bits : Nat) : Bool :=
  let d := (x - binary64Value bits).abs
  let ok (other : Nat) : Bool :=
    let d' := (x - binary64Value other).abs
    d < d' || (d == d' && bits % 2 == 0)
  finite bits && (bits == 0 || ok (bits - 1)) && (!finite (bits + 1) || ok (bits + 1))

def main (args : List String) : IO UInt32 := do
  let n := ((args.head?).bind String.toNat?).getD 20000
  let mut seed := (((args.drop 1).head?).bind String.toNat?).getD 1
  let mut bad := 0
  let mut nones := 0
  let mut ties := 0
  for _ in [:n] do
    let ((m, e), s) := sample.run seed
    seed := s
    let x := decimal m e
    for neg in [false, true] do
      match decimalToBinary64 neg m e with
      | none =>
        nones := nones + 1
        if !(overflowThreshold ≤ x) then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"WRONG none below the threshold: {m}e{e}"
      | some d =>
        let bits := d.toNat % 2 ^ 63
        if bits > 0 && (x - binary64Value bits).abs == (x - binary64Value (bits - 1)).abs then ties := ties + 1
        if !(x < overflowThreshold && d.toNat / 2 ^ 63 == (if neg then 1 else 0) && nearestB x bits) then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"WRONG {if neg then "-" else ""}{m}e{e}: got {d.toNat}"
  -- the value function itself, at known points
  let known : List (Nat × Rat) := [(0, 0), (1, (2 : Rat) ^ (-1074 : Int)), (0x3ff0000000000000, 1),
    (0x4000000000000000, 2), (0x3fe0000000000000, 1 / 2), (0x4008000000000000, 3),
    (0x0010000000000000, (2 : Rat) ^ (-1022 : Int)), (0x000fffffffffffff, (2 : Rat) ^ (-1022 : Int) - (2 : Rat) ^ (-1074 : Int)),
    (0x7fefffffffffffff, (2 : Rat) ^ (1024 : Nat) - (2 : Rat) ^ (971 : Nat)), (0x3fb999999999999a, 3602879701896397 / 36028797018963968)]
  for (bits, v) in known do
    if binary64Value bits != v then
      bad := bad + 1
      IO.println s!"VALUE WRONG at {bits}"
  IO.println s!"RoundingCheck: {2 * n} decimals ({nones} to infinity, {ties} exact ties), {known.length} known values, {bad} failures"
  return (if bad == 0 then 0 else 1)
