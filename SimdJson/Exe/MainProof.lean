import SimdJson.Exe.Theorems

/-!
# Glue for `SimdJson/Main.lean`

* `every_run_of_answer`: `exe_parses_json` with the input fixed to a given text and the
  conclusion weakened to any `ending` that every right `Answer` satisfies.
* `answer_of_json`, `answer_of_not_json`, `answer_of_long`: what `Answer` says in each case.
* `memoryNeeded_of_lt`, `memoryNeeded_of_le`: `memoryNeeded` with its `if` resolved.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format

theorem every_run_of_answer (text : List UInt8) (memory : Nat)
    (hmem : memoryNeeded text.length ≤ memory) (ending : Nat → ByteArray → Prop)
    (h : ∀ code out, Answer text code out → ending code out) :
    ElfRunsTo elf
      (fun start => start.Valid ∧ stdinText start = text ∧ memory ≤ start.physMemAvail)
      (fun _ result => result.signal = none ∧ result.stderr = [] ∧
        ending result.exitCode.toNat (toByteArray result.stdout))
      (prog := Program.pureWithSvc syscalls) :=
  ElfRunsTo.mono exe_parses_json
    (fun start ⟨hv, ht, hm⟩ => by
      refine ⟨hv, ?_⟩
      have hlen : start.stdin.length = text.length := by
        rw [← ht, stdinText, List.length_map]
      rw [hlen]
      exact Nat.le_trans hmem hm)
    (fun start _ ⟨_, ht, _⟩ ⟨hs, he, ha⟩ => ⟨hs, he, h _ _ (ht ▸ ha)⟩)
    (fun _ _ _ ho => ho)

theorem answer_of_json {text : List UInt8} {json : Json} {value : DomValue} {code : Nat}
    {out : ByteArray} (hshort : text.length < inputLimit) (hj : JsonGrammar text json)
    (hd : toDom json = some value) (ha : Answer text code out) :
    code = 0 ∧ decodeOutput out = some value := by
  cases ha with
  | parsed _ hj' hd' hdec =>
    have := grammar_unique _ _ _ hj' hj
    subst this
    rw [hd] at hd'
    cases hd'
    exact ⟨rfl, hdec⟩
  | unrepresentable _ hj' hd' =>
    have := grammar_unique _ _ _ hj' hj
    subst this
    rw [hd] at hd'
    cases hd'
  | notJson _ hn => exact absurd hj (hn json)
  | tooLong hl => exact absurd hshort (Nat.not_lt_of_le hl)

theorem answer_of_not_json {text : List UInt8} {code : Nat} {out : ByteArray}
    (hshort : text.length < inputLimit)
    (hn : ¬ ∃ json value, JsonGrammar text json ∧ toDom json = some value)
    (ha : Answer text code out) : code = 1 ∧ out.size = 0 := by
  cases ha with
  | parsed _ hj hd _ => exact absurd ⟨_, _, hj, hd⟩ hn
  | unrepresentable _ _ _ => exact ⟨rfl, rfl⟩
  | notJson _ _ => exact ⟨rfl, rfl⟩
  | tooLong hl => exact absurd hshort (Nat.not_lt_of_le hl)

theorem answer_of_long {text : List UInt8} {code : Nat} {out : ByteArray}
    (hlong : inputLimit ≤ text.length) (ha : Answer text code out) :
    code = 2 ∧ out.size = 0 := by
  cases ha with
  | parsed hl _ _ _ => exact absurd hl (Nat.not_lt_of_le hlong)
  | unrepresentable hl _ _ => exact absurd hl (Nat.not_lt_of_le hlong)
  | notJson hl _ => exact absurd hl (Nat.not_lt_of_le hlong)
  | tooLong _ => exact ⟨rfl, rfl⟩

theorem memoryNeeded_of_lt {n : Nat} (h : n < 2 ^ 31) : memoryNeeded n = 25 * n + 2 ^ 21 := by
  unfold memoryNeeded inputLimit
  split
  · rfl
  · omega

theorem memoryNeeded_of_le {n : Nat} (h : 2 ^ 31 ≤ n) : memoryNeeded n = 2 ^ 31 + 2 ^ 20 := by
  unfold memoryNeeded inputLimit
  split
  · omega
  · rfl

end SimdJson.Exe
