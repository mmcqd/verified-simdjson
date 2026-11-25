import SimdJson.Format.Tape
import SimdJson.Format.Stage2Tables

/-!
# What `_simdjson_stage2` computes: an executable model

The machine code of `asm/stage2.S` is 2,540 instructions of threaded code. This file describes
the *algorithm* it implements as a small state machine over mathematical objects (the input
bytes, Stage 1's index list, a tape and a string buffer that grow by appending), so that the
correctness proof splits in two independent halves:

* **the model is right** (pure mathematics, no machine state): on the output of a successful
  Stage 1, `run` returns a tape that decodes to `(parseJson input).bind toDom`, and fails exactly
  when that is `none` (`ModelCorrectStatement`);
* **the machine code computes the model** (`Proofs/Stage2*`): each handler of the kernel, from
  its label to the next dispatch, performs one `step`.

**This file is neither the specification of JSON nor the statement of the theorem** (those are
`Spec/Json.lean` and `Proofs/Stage2Statement.lean`); it is an intermediate description, and it
disappears from the final theorem. It is tested against the real kernel bit for bit
(`scripts/spec/ModelCheck.lean`).

## How the model relates to the kernel

The state `S` is the kernel's register state seen abstractly:

| model        | kernel                                                              |
|--------------|---------------------------------------------------------------------|
| `k`          | number of index entries consumed: `x2 = idx + 4 k`                  |
| `tape`       | the words written so far: `x4 = tape + 8 * tape.size`               |
| `scope`      | tape index of the innermost open container's slot: `x16`            |
| `count`      | elements / members so far in that container: `x29`                  |
| `str`        | the string-buffer bytes written so far: `x5 = strbuf + str.size`    |
| `ctrl`       | some copied string byte was `< 0x20`: the running minimum `v25`     |
| `bs`         | position of the next backslash not yet consumed by a string: `x8`   |

and a control point `Ctl` is a place where the kernel dispatches (`DISPATCH_ARR`, `DISPATCH_OBJ`,
`.Larray_continue`, `.Lobject_continue`, `.Larr_close`, `.Lobj_close`, `.Ldocument_end`); each
has exactly one code address.

The model reads only the input and Stage 1's real indices. It knows nothing of the 64 padding
bytes, the 8 sentinel index entries, the fast paths that peek at the byte after a scalar instead
of reading the next index, or the several number-parsing routes: wherever the document ends too
early the model simply fails, and it is the machine-code proof's job to show that the kernel,
whatever it reads past the end, fails too. While a container is open its tape slot holds the
kernel's back-link (saturated parent count, distance to the enclosing slot, parent context), as
described in the header of `asm/stage2.S`.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Format

/-- What Stage 2 is given: the input text and Stage 1's structural indices. -/
structure Input where
  bytes : Array UInt8
  idx : Array Nat

/-- The abstract state (see the table in the module doc). -/
structure S where
  k : Nat
  tape : Array UInt64
  scope : Nat
  count : Nat
  str : Array UInt8
  ctrl : Bool
  bs : Nat

/-- Where the kernel is about to dispatch. -/
inductive Ctl where
  /-- An array element starts at `p` (`DISPATCH_ARR` with `w9 = p`). -/
  | arrValue (p : Nat)
  /-- A member value starts at `p` (`DISPATCH_OBJ` with `w9 = p`). -/
  | objValue (p : Nat)
  /-- After an array element (`.Larray_continue`). -/
  | arrCont
  /-- After a member value (`.Lobject_continue`). -/
  | objCont
  /-- Close the innermost array; `count` is final (`.Larr_close`). -/
  | arrClose
  /-- Close the innermost object; `count` is final (`.Lobj_close`). -/
  | objClose
  /-- The root value is complete (`.Ldocument_end`). -/
  | docEnd

/-- Result of one step. -/
inductive Outcome where
  /-- The kernel returns `-1`. -/
  | fail
  /-- Continue at control point `c` in state `s`. -/
  | next (c : Ctl) (s : S)
  /-- The kernel returns `tape.size`; the tape and the string buffer start with these. -/
  | done (tape : Array UInt64) (str : Array UInt8)

/-! ## Reading the input -/

/-- Byte `i` of the input (`0` past the end; never used there). -/
def byte (inp : Input) (i : Nat) : UInt8 := inp.bytes.getD i 0

/-- `NEXT`: the position and byte of the next index entry, and the state after consuming it;
    `none` if Stage 1's indices are exhausted. -/
def next (inp : Input) (s : S) : Option (Nat × UInt8 × S) :=
  if h : s.k < inp.idx.size then
    some (inp.idx[s.k], byte inp inp.idx[s.k], { s with k := s.k + 1 })
  else none

/-- May `b` directly follow a number or a literal (whitespace, `,`, `]`, `}`)? -/
def isTerminator (b : UInt8) : Bool := Stage2Tables.terminator b.toNat == 1

/-- Position of the first backslash at or after `i`, or the input's length if there is none. -/
def firstBackslash (inp : Input) (i : Nat) : Nat :=
  match (List.range (inp.bytes.size - i)).find? (fun d => byte inp (i + d) == 0x5c) with
  | some d => i + d
  | none => inp.bytes.size

/-! ## Scalars -/

/-- Is `b` one of the characters a JSON number is made of? -/
def isNumberChar (b : UInt8) : Bool :=
  isDigit b || b == 0x2d || b == 0x2b || b == 0x2e || b == 0x65 || b == 0x45

/-- The longest run of number characters starting at `p` (at most `fuel` of them). -/
def numberRun (inp : Input) : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, p =>
    if p < inp.bytes.size && isNumberChar (byte inp p) then byte inp p :: numberRun inp fuel (p + 1)
    else []

/-- The number written at `p`: its `simdjson::dom` value and the position just after it.
    `none` if no JSON number starts at `p` or `simdjson::dom` cannot represent it. -/
def numberAt (inp : Input) (p : Nat) : Option (DomNumber × Nat) :=
  let run := numberRun inp (inp.bytes.size - p) p
  match parseNumber run with
  | none => none
  | some (n, rest) => (toDomNumber n).map (fun d => (d, p + (run.length - rest.length)))

/-- The two tape words of a number. -/
def numberWords : DomNumber → UInt64 × UInt64
  | .int v => (Tape.word Tape.tagInt 0, UInt64.ofInt v)
  | .uint v => (Tape.word Tape.tagUInt 0, UInt64.ofNat v)
  | .double bits => (Tape.word Tape.tagDouble 0, bits)

/-- Append a number to the tape. -/
def pushNumber (s : S) (d : DomNumber) : S :=
  { s with tape := (s.tape.push (numberWords d).1).push (numberWords d).2 }

/-- Do the bytes at `p` spell `lit`? -/
def spells (inp : Input) (p : Nat) (lit : List UInt8) : Bool :=
  p + lit.length ≤ inp.bytes.size && (List.range lit.length).all (fun i => byte inp (p + i) == lit.getD i 0)

/-- A scalar inside a container must be followed, within the input, by a terminator. -/
def terminatedAt (inp : Input) (q : Nat) : Bool :=
  q < inp.bytes.size && isTerminator (byte inp q)

/-- A root scalar may also be followed by the end of the input. -/
def rootTerminatedAt (inp : Input) (q : Nat) : Bool :=
  q == inp.bytes.size || terminatedAt inp q

/-- The literal value classes: tag, spelling. -/
def literalOf (cls : Nat) : Option (UInt8 × List UInt8) :=
  if cls = 3 then some (Tape.tagTrue, [0x74, 0x72, 0x75, 0x65])              -- true
  else if cls = 4 then some (Tape.tagFalse, [0x66, 0x61, 0x6c, 0x73, 0x65])  -- false
  else if cls = 5 then some (Tape.tagNull, [0x6e, 0x75, 0x6c, 0x6c])         -- null
  else none

/-! ## Strings -/

/-- The content of a string with its escapes decoded, and whether it contains a raw byte
    `< 0x20`; `none` on an invalid escape. (`simpleEscape`, `hex4` and `utf8Encode` are the
    specification's; unlike `parseStringBody` this does not stop at a quote — the content's extent
    comes from Stage 1 — and it reports control characters instead of failing on them, because
    the kernel checks them once, at the end of the document.) -/
def unescape : List UInt8 → Option (List UInt8 × Bool)
  | [] => some ([], false)
  | b :: rest =>
    if b != 0x5c then (unescape rest).map (fun (out, c) => (b :: out, c || b < 0x20))
    else
      match rest with
      | [] => none
      | x :: afterEscape =>
        if x != 0x75 then
          match simpleEscape x with
          | none => none
          | some c => (unescape afterEscape).map (fun (out, cc) => (c :: out, cc))
        else
          match afterEscape with
          | h1 :: h2 :: h3 :: h4 :: afterHex =>
            match hex4 h1 h2 h3 h4 with
            | none => none
            | some unit =>
              if unit < 0xD800 || 0xE000 ≤ unit then
                (unescape afterHex).map (fun (out, cc) => (utf8Encode unit ++ out, cc))
              else if 0xDC00 ≤ unit then none
              else
                match afterHex with
                | b2 :: u :: l1 :: l2 :: l3 :: l4 :: afterPair =>
                  if b2 == 0x5c && u == 0x75 then
                    match hex4 l1 l2 l3 l4 with
                    | none => none
                    | some low =>
                      if 0xDC00 ≤ low && low < 0xE000 then
                        (unescape afterPair).map (fun (out, cc) =>
                          (utf8Encode (0x10000 + (unit - 0xD800) * 0x400 + (low - 0xDC00)) ++ out, cc))
                      else none
                  else none
                | _ => none
          | _ => none

/-- The four bytes of a little-endian `uint32_t`. -/
def le32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat n, UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 24)]

/-- Append the string entry for `content` (already decoded): the tape word `"` with the string
    buffer offset, and in the string buffer `[u32 len][bytes][0x00]`. -/
def pushString (s : S) (content : List UInt8) (ctrl : Bool) (bs : Nat) : S :=
  { s with
    tape := s.tape.push (Tape.word Tape.tagString s.str.size)
    str := s.str ++ (le32 content.length ++ content ++ [0]).toArray
    ctrl := s.ctrl || ctrl
    bs := bs }

/-- **A string** whose opening quote is at `p`: its closing quote is the next index entry `q`.
    If the next unconsumed backslash lies before `q` the content is unescaped (and that
    backslash must lie inside this string); otherwise it is copied. -/
def stringAt (inp : Input) (s : S) (p : Nat) : Option S :=
  if h : s.k < inp.idx.size then
    let q := inp.idx[s.k]
    let s := { s with k := s.k + 1 }
    let content := (inp.bytes.extract (p + 1) q).toList
    if q > s.bs then
      if s.bs < p + 1 then none
      else
        match unescape content with
        | none => none
        | some (out, c) => some (pushString s out c (firstBackslash inp q))
    else some (pushString s content (content.any (· < 0x20)) s.bs)
  else none

/-! ## Containers -/

/-- Open a container in context `ctx` (`0` root, `1` array element, `2` member value): write the
    back-link slot and make it the innermost scope. -/
def openScope (s : S) (ctx : Nat) : S :=
  { s with
    tape := s.tape.push
      (UInt64.ofNat (min s.count Tape.maxCount * 2 ^ 40 + (s.tape.size - s.scope) * 8 + ctx))
    scope := s.tape.size }

/-- Close the innermost container: replace its slot by the open word, append the close word,
    restore the parent's count and scope from the back-link, and continue in the parent's
    context. -/
def closeScope (s : S) (openTag closeTag : UInt8) : Outcome :=
  let link := (s.tape.getD s.scope 0).toNat
  let s' : S :=
    { s with
      tape := (s.tape.setIfInBounds s.scope (Tape.openWord openTag s.count s.tape.size)).push
        (Tape.word closeTag s.scope)
      count := link / 2 ^ 40
      scope := s.scope - link / 8 % 2 ^ 37 }
  if link % 2 = 1 then .next .arrCont s'
  else if link / 2 % 2 = 1 then .next .objCont s'
  else .next .docEnd s'

/-- `ARRAY_OPEN`: open the scope, then look at the first token. -/
def arrayOpen (inp : Input) (s : S) (ctx : Nat) : Outcome :=
  match next inp (openScope s ctx) with
  | none => .fail
  | some (p, b, s) =>
    if b == 0x5d then .next .arrClose { s with count := 0 }       -- ']'
    else .next (.arrValue p) { s with count := 1 }

/-- `OBJ_KEY`: a member key whose opening quote is at `p`, then `:`, then the first token of the
    member's value. -/
def key (inp : Input) (s : S) (p : Nat) : Outcome :=
  match stringAt inp s p with
  | none => .fail
  | some s =>
    match next inp s with
    | none => .fail
    | some (_, b, s) =>
      if b != 0x3a then .fail                                     -- ':'
      else
        match next inp s with
        | none => .fail
        | some (p, _, s) => .next (.objValue p) s

/-- `OBJECT_OPEN`: open the scope, then expect a key or `}`. -/
def objectOpen (inp : Input) (s : S) (ctx : Nat) : Outcome :=
  match next inp (openScope s ctx) with
  | none => .fail
  | some (p, b, s) =>
    if b == 0x22 then key inp { s with count := 1 } p             -- '"'
    else if b == 0x7d then .next .objClose { s with count := 0 }  -- '}'
    else .fail

/-- A value starting at `p` inside a container; `ctx` is `1` in an array and `2` in an object,
    and `cont` is where to continue after a scalar. -/
def value (inp : Input) (s : S) (p : Nat) (ctx : Nat) (cont : Ctl) : Outcome :=
  let cls := Stage2Tables.valueClass (byte inp p).toNat
  if cls = 1 ∨ cls = 8 then
    match numberAt inp p with
    | none => .fail
    | some (d, q) => if terminatedAt inp q then .next cont (pushNumber s d) else .fail
  else if cls = 2 then
    match stringAt inp s p with
    | none => .fail
    | some s => .next cont s
  else if cls = 6 then arrayOpen inp s ctx
  else if cls = 7 then objectOpen inp s ctx
  else
    match literalOf cls with
    | none => .fail
    | some (tag, lit) =>
      if spells inp p lit && terminatedAt inp (p + lit.length) then
        .next cont { s with tape := s.tape.push (Tape.word tag 0) }
      else .fail

/-! ## The machine -/

/-- One dispatch-to-dispatch step of the kernel. -/
def step (inp : Input) (c : Ctl) (s : S) : Outcome :=
  match c with
  | .arrValue p => value inp s p 1 .arrCont
  | .objValue p => value inp s p 2 .objCont
  | .arrCont =>
    match next inp s with
    | none => .fail
    | some (_, b, s) =>
      if b == 0x2c then                                           -- ','
        match next inp { s with count := s.count + 1 } with
        | none => .fail
        | some (p, _, s) => .next (.arrValue p) s
      else if b == 0x5d then .next .arrClose s                    -- ']'
      else .fail
  | .objCont =>
    match next inp s with
    | none => .fail
    | some (_, b, s) =>
      if b == 0x2c then                                           -- ','
        match next inp { s with count := s.count + 1 } with
        | none => .fail
        | some (p, b, s) => if b == 0x22 then key inp s p else .fail
      else if b == 0x7d then .next .objClose s                    -- '}'
      else .fail
  | .arrClose => closeScope s Tape.tagArrayOpen Tape.tagArrayClose
  | .objClose => closeScope s Tape.tagObjectOpen Tape.tagObjectClose
  | .docEnd =>
    if s.k != inp.idx.size || s.ctrl then .fail
    else
      .done ((s.tape.push (Tape.word Tape.tagRoot 0)).setIfInBounds 0
        (Tape.word Tape.tagRoot (s.tape.size + 1))) s.str

/-- The state after the prologue: slot `0` is reserved for the root word. -/
def initial (inp : Input) : S :=
  { k := 0, tape := #[0], scope := 0, count := 0, str := #[], ctrl := false,
    bs := firstBackslash inp 0 }

/-- The first token: a root array or object, or a root scalar (which must be the only token,
    except that a root string is followed by its closing quote). -/
def start (inp : Input) : Outcome :=
  match next inp (initial inp) with
  | none => .fail
  | some (p, b, s) =>
    if b == 0x5b then arrayOpen inp s 0                           -- '['
    else if b == 0x7b then objectOpen inp s 0                     -- '{'
    else if b == 0x22 then                                        -- '"'
      match stringAt inp s p with
      | none => .fail
      | some s => .next .docEnd s
    else if s.k != inp.idx.size then .fail
    else
      match literalOf (Stage2Tables.valueClass b.toNat) with
      | some (tag, lit) =>
        if spells inp p lit && rootTerminatedAt inp (p + lit.length) then
          .next .docEnd { s with tape := s.tape.push (Tape.word tag 0) }
        else .fail
      | none =>
        match numberAt inp p with
        | none => .fail
        | some (d, q) => if rootTerminatedAt inp q then .next .docEnd (pushNumber s d) else .fail

/-- Iterate `step` (at most `fuel` times). -/
def iterate (inp : Input) : Nat → Outcome → Option (Array UInt64 × Array UInt8)
  | _, .fail => none
  | _, .done tape str => some (tape, str)
  | 0, .next _ _ => none
  | fuel + 1, .next c s => iterate inp fuel (step inp c s)

/-- **The model of `_simdjson_stage2`**: the tape and string-buffer contents it produces (the
    kernel returns `tape.size`), or `none` when it returns `-1`. Every step but a close consumes
    an index entry and there is at most one close per entry, so `2 * idx.size + 4` steps
    suffice. -/
def run (inp : Input) : Option (Array UInt64 × Array UInt8) :=
  iterate inp (2 * inp.idx.size + 4) (start inp)

/-! ## The model's result as a relation

`run` bounds the iteration with fuel so that it is a total function. The machine-code proof
follows the kernel however long it runs, so it is stated against the relation `Result` instead;
`RunResultStatement` says the two agree. -/

/-- `Result inp o r`: iterating `step` from outcome `o` ends in `r` (`none` = the kernel returns
    `-1`; `some (tape, str)` = it returns `tape.size` having written these). -/
inductive Result (inp : Input) : Outcome → Option (Array UInt64 × Array UInt8) → Prop
  | fail : Result inp .fail none
  | done (tape : Array UInt64) (str : Array UInt8) : Result inp (.done tape str) (some (tape, str))
  | next {c : Ctl} {s : S} {r : Option (Array UInt64 × Array UInt8)} :
      Result inp (step inp c s) r → Result inp (.next c s) r

/-- `Reach inp o x`: the control point and state `x` occurs when iterating `step` from `o`
    (including `o` itself, if it is one). -/
inductive Reach (inp : Input) : Outcome → Ctl × S → Prop
  | here (c : Ctl) (s : S) : Reach inp (.next c s) (c, s)
  | later {c : Ctl} {s : S} {x : Ctl × S} : Reach inp (step inp c s) x → Reach inp (.next c s) x

/-! ## What is to be proved about the model -/

/-- The input Stage 2 receives after a successful Stage 1 on `input`. -/
def inputOf (input : ByteArray) : Input :=
  { bytes := input.data, idx := (stage1IndexGlobal input).indices }

/-- **The model is right** (to be proved; pure, no machine state). For a text Stage 1 accepts
    (valid UTF-8, no unclosed string): if the text is JSON whose value `simdjson::dom` can
    represent, the model produces a tape that decodes to that value, whatever follows the
    model's bytes in the string buffer; otherwise the model fails. -/
def ModelCorrectStatement : Prop :=
  ∀ input : ByteArray,
    input.size < 2 ^ 31 →
    isValidUtf8 input = true → (stage1IndexGlobal input).unclosedString = false →
    match (parseJson input).bind toDom with
    | some v =>
      ∃ tape str, run (inputOf input) = some (tape, str) ∧
        ∀ strbuf : ByteArray, strbuf.data.extract 0 str.size = str →
          decodeTape { words := tape, strbuf := strbuf } = some v
    | none => run (inputOf input) = none

/-- **The fuel in `run` is enough** (to be proved; pure): iterating `step` from `start` always
    ends, in what `run` returns. -/
def RunResultStatement : Prop :=
  ∀ inp : Input, Result inp (start inp) (run inp)

/-- **What the machine-code proof needs to know about Stage 1's indices** (to be proved; pure,
    from the definition of `stage1IndexGlobal`): they are strictly increasing positions inside
    the input. -/
def IndexFactsStatement : Prop :=
  ∀ input : ByteArray,
    let idx := (stage1IndexGlobal input).indices
    (∀ (i j : Nat) (hij : i < j) (hj : j < idx.size), idx[i]'(Nat.lt_trans hij hj) < idx[j]) ∧
    (∀ (j : Nat) (hj : j < idx.size), idx[j] < input.size)

/-- The six structural characters `{ } [ ] : ,`. -/
def isStructural (b : UInt8) : Bool :=
  b == 0x7b || b == 0x7d || b == 0x5b || b == 0x5d || b == 0x3a || b == 0x2c

/-- A byte that continues a scalar token as Stage 1 sees it: not whitespace, not structural, not
    a quote, not a backslash. -/
def isScalarByte (b : UInt8) : Bool :=
  !(b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d) && !isStructural b && b != 0x22 && b != 0x5c

/-- **The index entry after a scalar** (to be proved; pure, from the definition of
    `stage1IndexGlobal`). If index entry `j` is the start of a run of scalar bytes that extends to
    position `t`, and the byte at `t` is a structural character, then the next index entry exists
    and is `t`. This is what lets the kernel, having parsed a number or literal and seen `,`,
    `]` or `}` right after it in the text, skip that index entry without reading it. -/
def IndexAfterScalarStatement : Prop :=
  ∀ input : ByteArray,
    let idx := (stage1IndexGlobal input).indices
    ∀ (j : Nat) (hj : j < idx.size) (t : Nat), idx[j] < t → t < input.size →
      (∀ i, idx[j] ≤ i → i < t → isScalarByte (input.data.getD i 0) = true) →
      isStructural (input.data.getD t 0) = true →
      ∃ hj' : j + 1 < idx.size, idx[j + 1] = t

end SimdJson.Model.Stage2
