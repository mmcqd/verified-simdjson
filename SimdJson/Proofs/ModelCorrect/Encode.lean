import SimdJson.Proofs.ModelCorrect.Numbers

/-!
# The tape segment of a value, and the decoder reads it back
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format SimdJson.Format.Tape

/-- The string-buffer entry of a string: `[u32 len][bytes][0]`. -/
def strEnt (s : List UInt8) : List UInt8 := le32 s.length ++ s ++ [0]

mutual
/-- Number of tape words of a value. -/
def tlen : DomValue → Nat
  | .number _ => 2
  | .array ds => 2 + tlenE ds
  | .object ms => 2 + tlenM ms
  | _ => 1
def tlenE : List DomValue → Nat
  | [] => 0
  | d :: ds => tlen d + tlenE ds
def tlenM : List (List UInt8 × DomValue) → Nat
  | [] => 0
  | (_, d) :: ms => 1 + tlen d + tlenM ms
end

mutual
/-- The string-buffer bytes of a value. -/
def encS : DomValue → List UInt8
  | .string s => strEnt s
  | .array ds => encSE ds
  | .object ms => encSM ms
  | _ => []
def encSE : List DomValue → List UInt8
  | [] => []
  | d :: ds => encS d ++ encSE ds
def encSM : List (List UInt8 × DomValue) → List UInt8
  | [] => []
  | (k, d) :: ms => strEnt k ++ encS d ++ encSM ms
end

mutual
/-- The tape words of a value whose first word is at index `ti` and whose first string entry is
    at string-buffer offset `si`. -/
def encT : DomValue → Nat → Nat → List UInt64
  | .null, _, _ => [word tagNull 0]
  | .bool true, _, _ => [word tagTrue 0]
  | .bool false, _, _ => [word tagFalse 0]
  | .number n, _, _ => [(numberWords n).1, (numberWords n).2]
  | .string _, _, si => [word tagString si]
  | .array ds, ti, si =>
    openWord tagArrayOpen ds.length (ti + 1 + tlenE ds) :: (encTE ds (ti + 1) si ++
      [word tagArrayClose ti])
  | .object ms, ti, si =>
    openWord tagObjectOpen ms.length (ti + 1 + tlenM ms) :: (encTM ms (ti + 1) si ++
      [word tagObjectClose ti])
def encTE : List DomValue → Nat → Nat → List UInt64
  | [], _, _ => []
  | d :: ds, ti, si => encT d ti si ++ encTE ds (ti + tlen d) (si + (encS d).length)
def encTM : List (List UInt8 × DomValue) → Nat → Nat → List UInt64
  | [], _, _ => []
  | (k, d) :: ms, ti, si =>
    word tagString si :: (encT d (ti + 1) (si + (strEnt k).length) ++
      encTM ms (ti + 1 + tlen d) (si + (strEnt k).length + (encS d).length))
end

mutual
/-- Every number is in a range the decoder accepts and every string is shorter than `2^32`. -/
def DomOK : DomValue → Prop
  | .number n => NumOK n
  | .string s => s.length < 2 ^ 32
  | .array ds => DomOKE ds
  | .object ms => DomOKM ms
  | _ => True
def DomOKE : List DomValue → Prop
  | [] => True
  | d :: ds => DomOK d ∧ DomOKE ds
def DomOKM : List (List UInt8 × DomValue) → Prop
  | [] => True
  | (k, d) :: ms => k.length < 2 ^ 32 ∧ DomOK d ∧ DomOKM ms
end

mutual
theorem encT_length : ∀ (d : DomValue) (ti si : Nat), (encT d ti si).length = tlen d
  | .null, _, _ => rfl
  | .bool true, _, _ => rfl
  | .bool false, _, _ => rfl
  | .number _, _, _ => rfl
  | .string _, _, _ => rfl
  | .array ds, ti, si => by
    simp only [encT, tlen, List.length_cons, List.length_append, encTE_length ds, List.length_singleton, List.length_nil]
    omega
  | .object ms, ti, si => by
    simp only [encT, tlen, List.length_cons, List.length_append, encTM_length ms, List.length_singleton, List.length_nil]
    omega
theorem encTE_length : ∀ (ds : List DomValue) (ti si : Nat), (encTE ds ti si).length = tlenE ds
  | [], _, _ => rfl
  | d :: ds, ti, si => by
    simp only [encTE, tlenE, List.length_append, encT_length d, encTE_length ds]
theorem encTM_length : ∀ (ms : List (List UInt8 × DomValue)) (ti si : Nat),
    (encTM ms ti si).length = tlenM ms
  | [], _, _ => rfl
  | (k, d) :: ms, ti, si => by
    simp only [encTM, tlenM, List.length_cons, List.length_append, encT_length d, encTM_length ms]
    omega
end

/-! ## Segments of a list -/

/-- `w` occurs in `L` at index `i`. -/
def At {α : Type} (L : List α) (i : Nat) (w : List α) : Prop := ∃ r, L.drop i = w ++ r

theorem At_append {α : Type} {L a b : List α} {i : Nat} :
    At L i (a ++ b) ↔ At L i a ∧ At L (i + a.length) b := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨⟨b ++ r, by simp [h]⟩, ⟨r, ?_⟩⟩
    rw [← List.drop_drop, h, List.append_assoc, List.drop_left]
  · rintro ⟨⟨r1, h1⟩, ⟨r2, h2⟩⟩
    refine ⟨r2, ?_⟩
    have : r1 = L.drop (i + a.length) := by rw [← List.drop_drop, h1, List.drop_left]
    rw [h1, this, h2, List.append_assoc]

theorem At_cons {α : Type} {L w : List α} {x : α} {i : Nat} :
    At L i (x :: w) ↔ L[i]? = some x ∧ At L (i + 1) w := by
  have := @At_append α L [x] w i
  simp only [List.singleton_append, List.length_singleton] at this
  rw [this]
  constructor
  · rintro ⟨⟨r, h⟩, h2⟩
    refine ⟨?_, h2⟩
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  · rintro ⟨h1, h2⟩
    refine ⟨⟨L.drop (i + 1), ?_⟩, h2⟩
    have hi : i < L.length := by
      rcases Nat.lt_or_ge i L.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at h1; cases h1
    rw [List.drop_eq_getElem_cons hi, List.getElem?_eq_getElem hi] at *
    simp_all

theorem At_get {α : Type} {L w : List α} {i j : Nat} (h : At L i w) (hj : j < w.length) :
    L[i + j]? = some w[j] := by
  obtain ⟨r, h⟩ := h
  have := congrArg (·[j]?) h
  simp only [List.getElem?_drop] at this
  rw [this, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

theorem At_take {α : Type} {L w : List α} {i : Nat} (h : At L i w) : (L.drop i).take w.length = w := by
  obtain ⟨r, h⟩ := h; rw [h, List.take_left]

/-! ## Tape words -/

theorem word_lt (t : UInt8) {p : Nat} (hp : p < 2 ^ 56) : t.toNat * 2 ^ 56 + p < 2 ^ 64 := by
  have := t.toNat_lt; omega

theorem word_toNat (t : UInt8) {p : Nat} (hp : p < 2 ^ 56) : (word t p).toNat = t.toNat * 2 ^ 56 + p := by
  have h := word_lt t hp
  exact UInt64.toNat_ofNat_of_lt' h

theorem tag_word (t : UInt8) {p : Nat} (hp : p < 2 ^ 56) : tag (word t p) = t := by
  apply UInt8.toNat_inj.mp
  simp only [tag, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, word_toNat t hp]
  have := t.toNat_lt
  rw [show (56 : UInt64).toNat % 64 = 56 from rfl, Nat.shiftRight_eq_div_pow]
  omega

theorem payload_word (t : UInt8) {p : Nat} (hp : p < 2 ^ 56) : payload (word t p) = p := by
  simp only [payload, word_toNat t hp]; omega

theorem word_ne_of_tag {a b : UInt8} {p q : Nat} (hp : p < 2 ^ 56) (hq : q < 2 ^ 56) (h : a ≠ b) :
    word a p ≠ word b q := fun e => h (by rw [← tag_word a hp, ← tag_word b hq, e])

theorem beq_word (a b : UInt8) : (word a 0 == word b 0) = (a == b) := by
  by_cases h : a = b
  · subst h; rw [beq_self_eq_true, beq_self_eq_true]
  · have := word_ne_of_tag (p := 0) (q := 0) (by decide) (by decide) h
    rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]

theorem tag_word0 (a : UInt8) : tag (word a 0) = a := tag_word a (by decide)

theorem openWord_eq {t : UInt8} {c c' close : Nat} (h : min c maxCount = min c' maxCount) :
    openWord t c close = openWord t c' close := by
  simp only [openWord, h]

theorem openWord_payload_lt {c close : Nat} (h : close + 1 < 2 ^ 32) :
    min c maxCount * 2 ^ 32 + (close + 1) < 2 ^ 56 := by
  have : min c maxCount ≤ 0xffffff := Nat.min_le_right _ _
  simp only [maxCount] at *; omega

/-! ## Reading strings back -/

theorem words_get {t : TapeImage} {i : Nat} {x : UInt64} {w : List UInt64}
    (h : At t.words.toList i (x :: w)) : t.words[i]? = some x := by
  rw [← Array.getElem?_toList]; exact (At_cons.1 h).1

theorem byte_get {t : TapeImage} {i j : Nat} {w : List UInt8} (h : At t.strbuf.data.toList i w)
    (hj : j < w.length) : Tape.byte t (i + j) = some w[j].toNat := by
  simp only [Tape.byte]
  rw [← Array.getElem?_toList, At_get h hj]; rfl

theorem u8_toNat_ofNat (m : Nat) : (UInt8.ofNat m).toNat = m % 256 := rfl

theorem le32_len (n : Nat) (hn : n < 2 ^ 32) :
    (UInt8.ofNat n).toNat + 2 ^ 8 * (UInt8.ofNat (n / 2 ^ 8)).toNat +
      2 ^ 16 * (UInt8.ofNat (n / 2 ^ 16)).toNat + 2 ^ 24 * (UInt8.ofNat (n / 2 ^ 24)).toNat = n := by
  simp only [u8_toNat_ofNat]
  omega

theorem decodeString_eq {t : TapeImage} {i si : Nat} {s : List UInt8} {w : List UInt64}
    (hw : At t.words.toList i (word tagString si :: w)) (hb : At t.strbuf.data.toList si (strEnt s))
    (hs : s.length < 2 ^ 32) (hsi : si < 2 ^ 56) : decodeString t i = some s := by
  simp only [decodeString, words_get hw, tag_word _ hsi, bne_self_eq_false, Bool.false_eq_true,
    ite_false, payload_word _ hsi]
  have hl : (strEnt s).length = s.length + 5 := by simp [strEnt, le32]; try omega
  have b0 := byte_get hb (j := 0) (by omega)
  simp only [Nat.add_zero] at b0
  rw [b0, byte_get hb (j := 1) (by omega),
    byte_get hb (j := 2) (by omega), byte_get hb (j := 3) (by omega)]
  have e0 : (strEnt s)[0]'(by omega) = UInt8.ofNat s.length := rfl
  have e1 : (strEnt s)[1]'(by omega) = UInt8.ofNat (s.length / 2 ^ 8) := rfl
  have e2 : (strEnt s)[2]'(by omega) = UInt8.ofNat (s.length / 2 ^ 16) := rfl
  have e3 : (strEnt s)[3]'(by omega) = UInt8.ofNat (s.length / 2 ^ 24) := rfl
  rw [e0, e1, e2, e3]
  simp only
  rw [le32_len _ hs]
  have e4 : (strEnt s)[4 + s.length]'(by omega) = 0 := by
    simp only [strEnt]
    rw [List.getElem_append_right (by simp [le32]; omega)]; simp [le32]
  rw [show si + 4 + s.length = si + (4 + s.length) by omega, byte_get hb (by omega), e4]
  simp only [UInt8.toNat_zero, beq_self_eq_true, ite_true, Option.some.injEq]
  rw [Array.toList_extract, List.extract_eq_drop_take,
    show si + (4 + s.length) - (si + 4) = s.length by omega]
  obtain ⟨r, hr⟩ := hb
  have : t.strbuf.data.toList.drop (si + 4) = s ++ ([0] ++ r) := by
    rw [← List.drop_drop, hr]; simp [strEnt, le32]
  rw [this, List.take_left]

/-! ## Reading values back -/

theorem tlen_pos (d : DomValue) : 1 ≤ tlen d := by
  cases d <;> simp [tlen] <;> omega

theorem signed_ofInt {v : Int} (h1 : -2 ^ 63 ≤ v) (h2 : v < 2 ^ 63) : signed (UInt64.ofInt v) = v := by
  have hm : 0 ≤ v % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  have hm2 : v % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by decide)
  have ht := Int.toNat_of_nonneg hm
  have e : (UInt64.ofInt v).toNat = (v % 2 ^ 64).toNat := by
    unfold UInt64.ofInt
    exact UInt64.toNat_ofNat_of_lt' (by rw [show UInt64.size = 2 ^ 64 from rfl]; omega)
  simp only [signed, e]
  split <;> omega

theorem decodeNumber_eq {n : DomNumber} (h : NumOK n) :
    decodeNumber (numberWords n).1 (numberWords n).2 = some n := by
  cases n with
  | int v =>
    simp only [NumOK] at h
    simp [decodeNumber, numberWords, signed_ofInt h.1 h.2]
  | uint v =>
    simp only [NumOK] at h
    have : (UInt64.ofNat v).toNat = v := UInt64.toNat_ofNat_of_lt' h.2
    simp [decodeNumber, numberWords, this, h.1, beq_word, tagInt, tagUInt]
  | double b =>
    simp only [NumOK] at h
    simp [decodeNumber, numberWords, h, beq_word, tagInt, tagUInt, tagDouble]

theorem dec_null (t : TapeImage) {ti si f : Nat} (hw : At t.words.toList ti (encT .null ti si)) :
    decodeValue t (f + 1) ti = some (.null, ti + tlen .null) := by
  simp only [encT] at hw
  simp only [decodeValue, words_get hw, tag_word0, beq_word, tlen]
  simp [tagNull, tagTrue, tagFalse, tagArrayOpen, tagObjectOpen, tagString]

theorem dec_true (t : TapeImage) {ti si f : Nat} (hw : At t.words.toList ti (encT (.bool true) ti si)) :
    decodeValue t (f + 1) ti = some (.bool true, ti + tlen (.bool true)) := by
  simp only [encT] at hw
  simp only [decodeValue, words_get hw, tag_word0, beq_word, tlen]
  simp [tagNull, tagTrue, tagFalse, tagArrayOpen, tagObjectOpen, tagString]

theorem dec_false (t : TapeImage) {ti si f : Nat} (hw : At t.words.toList ti (encT (.bool false) ti si)) :
    decodeValue t (f + 1) ti = some (.bool false, ti + tlen (.bool false)) := by
  simp only [encT] at hw
  simp only [decodeValue, words_get hw, tag_word0, beq_word, tlen]
  simp [tagNull, tagTrue, tagFalse, tagArrayOpen, tagObjectOpen, tagString]

theorem dec_number (t : TapeImage) {n : DomNumber} {ti si f : Nat} (hok : DomOK (.number n))
    (hw : At t.words.toList ti (encT (.number n) ti si)) :
    decodeValue t (f + 1) ti = some (.number n, ti + tlen (.number n)) := by
  simp only [encT] at hw
  have h2 : t.words[ti + 1]? = some (numberWords n).2 := by
    rw [← Array.getElem?_toList]; exact (At_cons.1 (At_cons.1 hw).2).1
  have hdn := decodeNumber_eq (n := n) hok
  have h1 := words_get hw
  cases n <;> simp only [numberWords] at h1 h2 hdn ⊢ <;>
    simp only [decodeValue, h1, h2, tag_word0, beq_word, tlen, hdn] <;>
    simp [tagNull, tagTrue, tagFalse, tagArrayOpen, tagObjectOpen, tagString, tagInt, tagUInt,
      tagDouble, hdn]

theorem dec_string (t : TapeImage) {s : List UInt8} {ti si f : Nat} (hok : DomOK (.string s))
    (hw : At t.words.toList ti (encT (.string s) ti si))
    (hb : At t.strbuf.data.toList si (encS (.string s))) (hsi : si + (encS (.string s)).length < 2 ^ 56) :
    decodeValue t (f + 1) ti = some (.string s, ti + tlen (.string s)) := by
  simp only [encT] at hw
  simp only [encS] at hb hsi
  have hs : decodeString t ti = some s := decodeString_eq hw hb hok (by omega)
  have hsi' : si < 2 ^ 56 := by omega
  have hne : ∀ b : UInt8, b ≠ tagString → word tagString si ≠ word b 0 := fun b hb =>
    word_ne_of_tag hsi' (by decide) (Ne.symm hb)
  have e1 : (word tagString si == word tagTrue 0) = false := beq_eq_false_iff_ne.mpr (hne _ (by decide))
  have e2 : (word tagString si == word tagFalse 0) = false := beq_eq_false_iff_ne.mpr (hne _ (by decide))
  have e3 : (word tagString si == word tagNull 0) = false := beq_eq_false_iff_ne.mpr (hne _ (by decide))
  simp only [decodeValue, words_get hw, tag_word _ hsi', hs, tlen, e1, e2, e3]
  simp [tagString, tagArrayOpen, tagObjectOpen]

def PV (t : TapeImage) (d : DomValue) : Prop := ∀ (ti si f : Nat), DomOK d →
    At t.words.toList ti (encT d ti si) → At t.strbuf.data.toList si (encS d) →
    ti + tlen d < 2 ^ 32 → si + (encS d).length < 2 ^ 56 → tlen d ≤ f →
    decodeValue t f ti = some (d, ti + tlen d)

def PE (t : TapeImage) (ds : List DomValue) : Prop := ∀ (ti si f : Nat), DomOKE ds →
    At t.words.toList ti (encTE ds ti si) → At t.strbuf.data.toList si (encSE ds) →
    ti + tlenE ds < 2 ^ 32 → si + (encSE ds).length < 2 ^ 56 → tlenE ds + 1 ≤ f →
    decodeElements t f ti (ti + tlenE ds) = some ds

def PM (t : TapeImage) (ms : List (List UInt8 × DomValue)) : Prop := ∀ (ti si f : Nat),
    DomOKM ms → At t.words.toList ti (encTM ms ti si) → At t.strbuf.data.toList si (encSM ms) →
    ti + tlenM ms < 2 ^ 32 → si + (encSM ms).length < 2 ^ 56 → tlenM ms + 1 ≤ f →
    decodeMembers t f ti (ti + tlenM ms) = some ms

theorem decodeValue_arr (t : TapeImage) {f i close count : Nat} {w : UInt64}
    (h : t.words[i]? = some w) (htag : tag w = tagArrayOpen)
    (hm : matchingClose t i w tagArrayClose = some (close, count)) :
    decodeValue t (f + 1) i = match decodeElements t f (i + 1) close with
      | some vs => if count == min vs.length maxCount then some (.array vs, close + 1) else none
      | none => none := by
  rw [decodeValue, h]
  simp only [htag, beq_self_eq_true, ite_true, hm]
  rfl

theorem decodeValue_obj (t : TapeImage) {f i close count : Nat} {w : UInt64}
    (h : t.words[i]? = some w) (htag : tag w = tagObjectOpen)
    (hm : matchingClose t i w tagObjectClose = some (close, count)) :
    decodeValue t (f + 1) i = match decodeMembers t f (i + 1) close with
      | some ms => if count == min ms.length maxCount then some (.object ms, close + 1) else none
      | none => none := by
  rw [decodeValue, h]
  simp only [htag, show (tagObjectOpen == tagArrayOpen) = false by decide, beq_self_eq_true,
    ite_true, hm, Bool.false_eq_true, ite_false]
  rfl

theorem matchingClose_eq (t : TapeImage) {i close c : Nat} {o cl : UInt8}
    (hlt : i < close) (hc : close + 1 < 2 ^ 32) (h : t.words[close]? = some (word cl i)) :
    matchingClose t i (openWord o c close) cl = some (close, min c maxCount) := by
  have hpl := openWord_payload_lt (c := c) hc
  have hm : (min c maxCount * 2 ^ 32 + (close + 1)) % 2 ^ 32 - 1 = close := by
    simp only [maxCount] at *; omega
  have hd : (min c maxCount * 2 ^ 32 + (close + 1)) / 2 ^ 32 = min c maxCount := by
    simp only [maxCount] at *; omega
  simp only [matchingClose, openWord, payload_word _ hpl, hm, hd, h, hlt, decide_true,
    beq_self_eq_true, Bool.and_self, ite_true]

theorem dec_array (t : TapeImage) {ds : List DomValue} {ti si f : Nat} (hE : PE t ds)
    (hok : DomOK (.array ds)) (hw : At t.words.toList ti (encT (.array ds) ti si))
    (hb : At t.strbuf.data.toList si (encS (.array ds))) (hti : ti + tlen (.array ds) < 2 ^ 32)
    (hsi : si + (encS (.array ds)).length < 2 ^ 56) (hf : tlen (.array ds) ≤ f + 1) :
    decodeValue t (f + 1) ti = some (.array ds, ti + tlen (.array ds)) := by
    simp only [encT] at hw
    simp only [encS] at hb hsi
    simp only [tlen] at hti hf ⊢
    simp only [DomOK] at hok
    have hw0 := words_get hw
    have hw1 := (At_cons.1 hw).2
    rw [At_append, encTE_length] at hw1
    have hcl : t.words[ti + 1 + tlenE ds]? = some (word tagArrayClose ti) := words_get hw1.2
    have hpl := openWord_payload_lt (c := ds.length) (close := ti + 1 + tlenE ds) (by omega)
    have he := hE (ti + 1) si f hok hw1.1 hb (by omega) hsi (by omega)
    rw [decodeValue_arr t hw0 (by simp only [openWord]; exact tag_word _ hpl)
      (matchingClose_eq t (by omega) (by omega) hcl), he]
    simp only [beq_self_eq_true, ite_true]
    congr 2; omega

theorem dec_object (t : TapeImage) {ms : List (List UInt8 × DomValue)} {ti si f : Nat} (hM : PM t ms)
    (hok : DomOK (.object ms)) (hw : At t.words.toList ti (encT (.object ms) ti si))
    (hb : At t.strbuf.data.toList si (encS (.object ms))) (hti : ti + tlen (.object ms) < 2 ^ 32)
    (hsi : si + (encS (.object ms)).length < 2 ^ 56) (hf : tlen (.object ms) ≤ f + 1) :
    decodeValue t (f + 1) ti = some (.object ms, ti + tlen (.object ms)) := by
    simp only [encT] at hw
    simp only [encS] at hb hsi
    simp only [tlen] at hti hf ⊢
    simp only [DomOK] at hok
    have hw0 := words_get hw
    have hw1 := (At_cons.1 hw).2
    rw [At_append, encTM_length] at hw1
    have hcl : t.words[ti + 1 + tlenM ms]? = some (word tagObjectClose ti) := words_get hw1.2
    have hpl := openWord_payload_lt (c := ms.length) (close := ti + 1 + tlenM ms) (by omega)
    have he := hM (ti + 1) si f hok hw1.1 hb (by omega) hsi (by omega)
    rw [decodeValue_obj t hw0 (by simp only [openWord]; exact tag_word _ hpl)
      (matchingClose_eq t (by omega) (by omega) hcl), he]
    simp only [beq_self_eq_true, ite_true]
    congr 2; omega

theorem dec_cons (t : TapeImage) {d : DomValue} {ds : List DomValue} {ti si f : Nat} (hV : PV t d)
    (hE : PE t ds) (hok : DomOKE (d :: ds)) (hw : At t.words.toList ti (encTE (d :: ds) ti si))
    (hb : At t.strbuf.data.toList si (encSE (d :: ds))) (hti : ti + tlenE (d :: ds) < 2 ^ 32)
    (hsi : si + (encSE (d :: ds)).length < 2 ^ 56) (hf : tlenE (d :: ds) + 1 ≤ f + 1) :
    decodeElements t (f + 1) ti (ti + tlenE (d :: ds)) = some (d :: ds) := by
    simp only [encTE] at hw
    simp only [encSE] at hb hsi
    simp only [tlenE] at hti hf ⊢
    simp only [DomOKE] at hok
    rw [At_append, encT_length] at hw
    rw [At_append] at hb
    simp only [List.length_append] at hsi
    have := tlen_pos d
    have h1 := hV ti si f hok.1 hw.1 hb.1 (by omega) (by omega) (by omega)
    have h2 := hE (ti + tlen d) (si + (encS d).length) f hok.2 hw.2 hb.2 (by omega)
      (by omega) (by omega)
    have := tlen_pos d
    rw [show ti + (tlen d + tlenE ds) = ti + tlen d + tlenE ds by omega]
    simp only [decodeElements, h1, h2]
    simp
    omega

theorem dec_mcons (t : TapeImage) {k : List UInt8} {d : DomValue} {ms : List (List UInt8 × DomValue)}
    {ti si f : Nat} (hV : PV t d) (hM : PM t ms) (hok : DomOKM ((k, d) :: ms))
    (hw : At t.words.toList ti (encTM ((k, d) :: ms) ti si))
    (hb : At t.strbuf.data.toList si (encSM ((k, d) :: ms))) (hti : ti + tlenM ((k, d) :: ms) < 2 ^ 32)
    (hsi : si + (encSM ((k, d) :: ms)).length < 2 ^ 56) (hf : tlenM ((k, d) :: ms) + 1 ≤ f + 1) :
    decodeMembers t (f + 1) ti (ti + tlenM ((k, d) :: ms)) = some ((k, d) :: ms) := by
    simp only [encTM] at hw
    simp only [encSM] at hb hsi
    simp only [tlenM] at hti hf ⊢
    simp only [DomOKM] at hok
    have hk : decodeString t ti = some k :=
      decodeString_eq hw ((At_append.1 (At_append.1 hb).1).1) hok.1
        (by simp only [List.length_append] at hsi; omega)
    have hw1 := (At_cons.1 hw).2
    rw [At_append, encT_length] at hw1
    rw [At_append, At_append] at hb
    simp only [List.length_append] at hsi
    have := tlen_pos d
    have h1 := hV (ti + 1) (si + (strEnt k).length) f hok.2.1 hw1.1 hb.1.2 (by omega)
      (by omega) (by omega)
    have h2 := hM (ti + 1 + tlen d) (si + (strEnt k).length + (encS d).length) f
      hok.2.2 hw1.2 (by have := hb.2; simp only [List.length_append] at this; rw [Nat.add_assoc]; exact this) (by omega) (by omega) (by omega)
    rw [show ti + (1 + tlen d + tlenM ms) = ti + 1 + tlen d + tlenM ms by omega]
    simp only [decodeMembers, hk, h1, h2]
    simp
    omega

theorem dec_V (t : TapeImage) (n : Nat)
    (ihV : ∀ d : DomValue, 2 * tlen d + 1 < n → PV t d)
    (ihE : ∀ ds : List DomValue, 2 * tlenE ds + 2 < n → PE t ds)
    (ihM : ∀ ms : List (List UInt8 × DomValue), 2 * tlenM ms + 2 < n → PM t ms) :
    ∀ d : DomValue, 2 * tlen d + 1 = n → PV t d := by
  intro d hn ti si f hok hw hb hti hsi hf
  cases f with
  | zero => have := tlen_pos d; omega
  | succ f =>
    cases d with
    | null => exact dec_null t hw
    | bool b => cases b with
      | true => exact dec_true t hw
      | false => exact dec_false t hw
    | number n => exact dec_number t hok hw
    | string s => exact dec_string t hok hw hb hsi
    | array ds =>
      exact dec_array t (ihE ds (by simp only [tlen] at hn; omega)) hok hw hb hti hsi hf
    | object ms =>
      exact dec_object t (ihM ms (by simp only [tlen] at hn; omega)) hok hw hb hti hsi hf

theorem dec_E (t : TapeImage) (n : Nat)
    (ihV : ∀ d : DomValue, 2 * tlen d + 1 < n → PV t d)
    (ihE : ∀ ds : List DomValue, 2 * tlenE ds + 2 < n → PE t ds) :
    ∀ ds : List DomValue, 2 * tlenE ds + 2 = n → PE t ds := by
  intro ds hn ti si f hok hw hb hti hsi hf
  cases f with
  | zero => omega
  | succ f =>
    cases ds with
    | nil => simp [decodeElements, tlenE]
    | cons d ds =>
      have := tlen_pos d
      simp only [tlenE] at hn
      exact dec_cons t (ihV d (by omega)) (ihE ds (by omega)) hok hw hb hti hsi hf

theorem dec_M (t : TapeImage) (n : Nat)
    (ihV : ∀ d : DomValue, 2 * tlen d + 1 < n → PV t d)
    (ihM : ∀ ms : List (List UInt8 × DomValue), 2 * tlenM ms + 2 < n → PM t ms) :
    ∀ ms : List (List UInt8 × DomValue), 2 * tlenM ms + 2 = n → PM t ms := by
  intro ms hn ti si f hok hw hb hti hsi hf
  cases f with
  | zero => omega
  | succ f =>
    cases ms with
    | nil => simp [decodeMembers, tlenM]
    | cons kd ms =>
      obtain ⟨k, d⟩ := kd
      simp only [tlenM] at hn
      exact dec_mcons t (ihV d (by omega)) (ihM ms (by omega)) hok hw hb hti hsi hf

theorem dec_all (t : TapeImage) : ∀ n : Nat,
    (∀ d : DomValue, 2 * tlen d + 1 < n → PV t d) ∧
    (∀ ds : List DomValue, 2 * tlenE ds + 2 < n → PE t ds) ∧
    (∀ ms : List (List UInt8 × DomValue), 2 * tlenM ms + 2 < n → PM t ms) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨fun d hd => ?_, fun ds hd => ?_, fun ms hd => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
      · exact ihV d h
      · exact dec_V t n ihV ihE ihM d h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
      · exact ihE ds h
      · exact dec_E t n ihV ihE ds h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
      · exact ihM ms h
      · exact dec_M t n ihV ihM ms h

theorem dec_value (t : TapeImage) (d : DomValue) : PV t d :=
  (dec_all t (2 * tlen d + 2)).1 d (by omega)

end SimdJson.Proofs.ModelCorrect
