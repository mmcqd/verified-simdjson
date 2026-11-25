import SimdJson.Exe.Statement

/-!
# `elf` as its list of 4,096-byte chunks

`elf` is `List.flatten` of fifteen literal chunks (`chunked_file_bytes%`). `fc_elfChunks` is
that list of chunks, read off `elf`'s definition by a command (nothing is trusted: the kernel
checks `fc_elf_eq : elf = fc_elfChunks.flatten`). With it, `fc_elf_drop_split` skips whole chunks
without walking through their bytes, which keeps the kernel's work for a far-away region small.
-/

namespace SimdJson.Exe.FileContents

open Lean Elab Command in
/-- Define `fc_elfChunks` as the argument of the `List.flatten` that is `elf`'s definition. -/
elab "fc_define_elf_chunks" : command => do
  let some (.defnInfo d) := (← getEnv).find? ``SimdJson.Exe.elf
    | throwError "fc_define_elf_chunks: `elf` is not a definition"
  let_expr List.flatten _ chunks := d.value
    | throwError "fc_define_elf_chunks: `elf` is not a `List.flatten`"
  let n := `SimdJson.Exe.FileContents.fc_elfChunks
  let ty := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero])
    (mkApp (mkConst ``BitVec) (mkNatLit 8)))
  let val : DefinitionVal :=
    { name := n, levelParams := [], type := ty, value := chunks, hints := .opaque,
      safety := .safe, all := [n] }
  liftCoreM <| addDecl (.defnDecl val)

fc_define_elf_chunks

theorem fc_elf_eq : elf = fc_elfChunks.flatten := rfl

/-- `l` has length `n` (tail-recursive, for the kernel). -/
def fc_lenIs {α : Type} : List α → Nat → Bool
  | [], 0 => true
  | _ :: as, n + 1 => fc_lenIs as n
  | _, _ => false

theorem fc_lenIs_sound {α : Type} : ∀ (l : List α) (n : Nat), fc_lenIs l n = true → l.length = n
  | [], 0, _ => rfl
  | _ :: as, n + 1, h => by simp only [List.length_cons, fc_lenIs_sound as n h]
  | [], _ + 1, h => by simp [fc_lenIs] at h
  | _ :: _, 0, h => by simp [fc_lenIs] at h

theorem fc_elfChunks_length : ∀ l ∈ fc_elfChunks, l.length = 4096 := by
  have h : fc_elfChunks.all (fun l => fc_lenIs l 4096) = true := by decide +kernel
  intro l hl
  exact fc_lenIs_sound l 4096 (List.all_eq_true.mp h l hl)

theorem fc_drop_flatten {α : Type} (c : Nat) :
    ∀ (L : List (List α)) (k : Nat), (∀ l ∈ L, l.length = c) →
      L.flatten.drop (c * k) = (L.drop k).flatten
  | [], k, _ => by simp
  | l :: L, 0, _ => by simp
  | l :: L, k + 1, h => by
    have hl : l.length = c := h l (by simp)
    have ih := fc_drop_flatten c L k (fun l' hl' => h l' (by simp [hl']))
    have e : c * (k + 1) = l.length + c * k := by rw [Nat.mul_succ, hl, Nat.add_comm]
    rw [List.flatten_cons, e, List.drop_length_add_append, ih, List.drop_succ_cons]

/-- Bytes `a + b` onwards of `elf`, starting from chunk `k`. -/
theorem fc_elf_drop_split (a b k r : Nat) (h : a + b = 4096 * k + r) :
    (elf.drop a).drop b = ((fc_elfChunks.drop k).flatten).drop r := by
  rw [List.drop_drop, h, ← List.drop_drop, fc_elf_eq,
    fc_drop_flatten 4096 fc_elfChunks k fc_elfChunks_length]

end SimdJson.Exe.FileContents
