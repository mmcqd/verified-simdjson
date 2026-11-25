import SimdJson.Model.Stage2Float
/-!
Test driver for the kernel's decimal-to-double arithmetic as transcribed in
`SimdJson/Model/Stage2Float.lean`: do `elInline` and `elGeneral` agree with the specification's
`decimalToBinary64` whenever they return a result?

  lake env lean --run scripts/spec/FloatCheck.lean [N] [SEED]

Checks `ElInlineCorrectStatement` and `ElGeneralCorrectStatement` on `N` pseudo-random
`(sig, q)` pairs per family (default 20000): uniform 64-bit significands, short significands,
significands near powers of two and of ten, exact halfway cases between adjacent doubles for
small `|q|`, exact midpoints with negative `q` (`sig = odd 54-bit · 5^k`, `q = -k`) and their
neighbours, and the extremes of `q`. Prints counts and every counterexample.
-/
open SimdJson.Format SimdJson.Model.Stage2

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The specification's result, without the `implemented_by` shortcut (verbatim copy). -/
def reference (sig : Nat) (q : Int) : Option Nat :=
  (binary64Bits (sig * 10 ^ q.toNat) (10 ^ (-q).toNat))

def main (args : List String) : IO Unit := do
  let n := ((args.head?).bind String.toNat?).getD 20000
  let mut seed := (((args.drop 1).head?).bind String.toNat?).getD 1
  let mut inlineHit := 0
  let mut inlineDefer := 0
  let mut generalHit := 0
  let mut generalFallback := 0
  let mut bad := 0
  for round in [:n] do
    for family in [:8] do
      seed := lcg seed
      let r1 := seed
      seed := lcg seed
      let r2 := seed
      seed := lcg seed
      let r3 := seed
      let sig : Nat :=
        match family with
        | 0 => r1
        | 1 => r1 % 10 ^ (1 + r2 % 19)
        | 2 => 2 ^ (r2 % 64) + (r1 % 5) - 2
        | 3 => 10 ^ (r2 % 20) + (r1 % 5) - 2
        | 4 => (2 * (2 ^ 52 + r1 % 2 ^ 52) + 1) * 2 ^ (r2 % 10)      -- halfway mantissas
        | 5 => r1 % 2 ^ (1 + r2 % 64)
        | 6 => (2 ^ 53 + 2 * (r1 % 2 ^ 52) + 1) * 5 ^ (r2 % 5)       -- exact midpoints at q = -k
        | _ => (2 ^ 52 + r1 % 2 ^ 52) * 5 ^ (r2 % 5) + (r1 / 2 ^ 60) - 8
      let sig := if sig == 0 || sig ≥ 2 ^ 64 then 1 + r1 % 1000 else sig
      let q : Int :=
        if family == 6 || family == 7 then -((r2 % 5 : Nat) : Int) - (if r3 % 4 == 0 then (r3 / 4 % 3 : Nat) else 0) else
        match (round + family) % 5 with
        | 0 => (r3 % 96 : Nat) - 48
        | 1 => (r3 % 651 : Nat) - 342
        | 2 => (r3 % 47 : Nat) - 23
        | 3 => (r3 % 40 : Nat) - 345 + (if r2 % 2 == 0 then 0 else 630)
        | _ => (r3 % 700 : Nat) - 350
      let want := reference sig q
      match elInline sig q with
      | some bits =>
        inlineHit := inlineHit + 1
        if want != some bits then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"INLINE WRONG sig={sig} q={q}: got {bits} want {want}"
      | none => inlineDefer := inlineDefer + 1
      match elGeneral sig q with
      | .value bits =>
        generalHit := generalHit + 1
        if want != some bits then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"GENERAL WRONG sig={sig} q={q}: got {bits} want {want}"
      | .zero =>
        generalHit := generalHit + 1
        if want != some 0 then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"GENERAL ZERO WRONG sig={sig} q={q}: want {want}"
      | .infinite =>
        generalHit := generalHit + 1
        if want != none then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"GENERAL INF WRONG sig={sig} q={q}: want {want}"
      | .fallback => generalFallback := generalFallback + 1
  IO.println s!"FloatCheck: inline {inlineHit} results / {inlineDefer} deferred; general {generalHit} results / {generalFallback} fallbacks; {bad} WRONG"
