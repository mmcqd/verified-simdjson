import SimdJson.Model.Stage2
/-!
Test driver for `SimdJson.Stage2.StateOk` (`Proofs/Stage2Interface.lean`): do the bounds the
machine-code invariant assumes about the model state hold at every control point of real runs?

  lake env lean --run scripts/spec/InvCheck.lean LISTFILE

`LISTFILE` has one line per input, starting with the input's path (a `tapelist.txt` works). The
checks below restate `StateOk`'s fields as booleans; keep them in step with it. Prints the number
of control points checked and every violation.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2

def pendingWords : Ctl → Nat
  | .arrValue _ => 2 | .objValue _ => 2 | .arrClose => 1 | .objClose => 1 | _ => 0
def pendingStrBytes : Ctl → Nat
  | .arrValue _ => 3 | .objValue _ => 3 | _ => 0
def isDocEnd : Ctl → Bool
  | .docEnd => true | _ => false

def violations (inp : Input) (c : Ctl) (s : S) : List String :=
  let b0 := byte inp (inp.idx.getD 0 0)
  (if 1 ≤ s.k then [] else ["k_pos"]) ++
  (if s.k ≤ inp.idx.size then [] else ["k_le"]) ++
  (if s.tape.size + pendingWords c ≤ 2 * s.k + 1 then [] else ["tape_room"]) ++
  (if 1 ≤ s.tape.size then [] else ["tape_pos"]) ++
  (if s.scope < s.tape.size then [] else ["scope_lt"]) ++
  (if s.count ≤ s.k then [] else ["count_le"]) ++
  (if s.str.size + pendingStrBytes c ≤ 3 * (inp.idx.getD (s.k - 1) 0 + 1) then [] else ["str_room"]) ++
  (if s.bs ≤ inp.bytes.size then [] else ["bs_le"]) ++
  (if isDocEnd c || b0 == 0x5b || b0 == 0x7b then [] else ["root_open"])

def main (args : List String) : IO Unit := do
  let list ← IO.FS.readFile args.head!
  let mut points := 0
  let mut bad := 0
  for line in list.splitOn "\n" do
    if line.isEmpty then continue
    let path := (line.splitOn " ").head!
    let input ← IO.FS.readBinFile path
    if !isValidUtf8 input || (stage1IndexGlobal input).unclosedString then continue
    let inp := inputOf input
    let mut o := start inp
    let mut fuel := 2 * inp.idx.size + 4
    while fuel > 0 do
      fuel := fuel - 1
      match o with
      | .next c s =>
        points := points + 1
        let v := violations inp c s
        if !v.isEmpty then
          bad := bad + 1
          if bad ≤ 20 then IO.println s!"VIOLATION {v} in {path} (k = {s.k})"
        o := step inp c s
      | _ => fuel := 0
  IO.println s!"InvCheck: {points} control points checked, {bad} violations"
