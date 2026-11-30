import CrossWordStripes
import CrossWordMass

namespace CrossWordWitness
open CrossParityCertificate CrossPinKernel

def pack (f : α → Bool) (xs : List α) : Nat :=
  xs.foldr (fun a k => 2*k + if f a then 1 else 0) 0

private theorem low (k : Nat) (b : Bool) :
    (2*k + if b then 1 else 0).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_to_div_mod] <;> omega
private theorem high (k i : Nat) (b : Bool) :
    (2*k + if b then 1 else 0).testBit (i+1) = k.testBit i := by
  rw [Nat.testBit_add_one]
  congr 1
  cases b <;> simp <;> omega

theorem read_pack (f : α → Bool) (xs : List α) (i : Nat) :
    (pack f xs).testBit i = ((xs[i]?).map f).getD false := by
  induction xs generalizing i with
  | nil => simp [pack]
  | cons x xs ih =>
    cases i with
    | zero => simpa [pack] using low (pack f xs) (f x)
    | succ i => simpa only [pack, List.foldr_cons, high, List.getElem?_cons_succ] using ih i

theorem count_pack (f : α → Bool) (xs : List α) :
    bitSize (pack f xs) xs.length = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have count : ((List.range xs.length).filter ((pack f xs).testBit)).length =
        (xs.filter f).length := ih
    change ((List.range (xs.length+1)).filter (2*pack f xs + if f x then 1 else 0).testBit).length = _
    rw [List.range_succ_eq_map, List.filter_cons, low]
    have rem : ((2*pack f xs + if f x then 1 else 0).testBit ∘ Nat.succ) = (pack f xs).testBit :=
      funext (fun i => high _ i _)
    rw [List.filter_cons]
    cases eq : f x <;> simp [eq] at rem <;> simp [eq,List.filter_map,rem,count]

/-- Decode one bit from each packed hub column into an ordinary hub mask. -/
def witness (w : Nat) : Nat := pack (fun p : Nat => p.testBit (25*w)) pins

theorem witness_bit (w i : Nat) (hi : i < 672) :
    (witness w).testBit i = CrossWordStripes.selected w i := by
  have h : i < pins.length := compatible.1.symm ▸ hi
  rw [witness, read_pack, List.getElem?_eq_getElem h, CrossWordStripes.selected, getElem!_pos pins i h]
  rfl

theorem witness_high (w i : Nat) (hi : 672 ≤ i) : (witness w).testBit i = false := by
  rw [witness, read_pack, List.getElem?_eq_none (by rw [compatible.1]; exact hi)]
  rfl

private theorem hubs_length : hubRows.length = 672 := by
  simpa only [odds, List.length_map] using compatible.2.1

private theorem odd_bit (w i : Nat) (hi : i < 672) :
    (oddMask w).testBit i = rowOdd w hubRows[i]! := by
  have h : i < hubRows.length := hubs_length.symm ▸ hi
  change (pack (rowOdd w) hubRows).testBit i = _
  rw [read_pack, List.getElem?_eq_getElem h, getElem!_pos hubRows i h]
  rfl

theorem card_witness (w : Nat) : card (witness w) = CrossPackedWordMass.bitWordCount pins w := by
  have eq := count_pack (fun p : Nat => p.testBit (25*w)) pins
  rw [compatible.1] at eq
  exact eq

theorem card_odd (w : Nat) (hw : w < wordCount) :
    oddCount w = CrossPackedWordMass.bitWordCount odds w := by
  have count := count_pack (rowOdd w) hubRows
  rw [hubs_length] at count
  change bitSize (pack (rowOdd w) hubRows) 672 = _
  rw [count]
  simp only [CrossPackedWordMass.bitWordCount, odds, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro row hrow
  exact (CrossWordStripes.hub_odd w hw row hrow).symm

theorem valid_witness (w : Nat) (hw : w < wordCount) : validPins w (witness w) = true := by
  have subset : witness w &&& oddMask w = witness w := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 672
    · rw [witness_bit _ _ hi, odd_bit _ _ hi]
      cases val : CrossWordStripes.selected w i with
      | false => rfl
      | true => rw [CrossWordStripes.selected_is_odd _ _ hw hi val]; rfl
    · simp [witness_high _ _ (by omega : 672 ≤ i)]
  have cap : card (witness w) ≤ partSize := by
    rw [card_witness]
    exact CrossPackedWordMass.per_word_bit_cap w hw
  have independent : (edges.all fun (u,v,_) =>
      !((witness w).testBit u && (witness w).testBit (partSize+v))) = true := by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨u,v,c⟩ := e
    have h := List.all_eq_true.mp graph_valid.2.2.1 (u,v,c) he
    change (((decide (u < 336) && decide (v < 336)) && decide (0 < c)) && decide (c ≤ 15)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : u < 672 := by omega
    have h2 : partSize+v < 672 := by change 336+v < 672; omega
    change (!((witness w).testBit u && (witness w).testBit (partSize+v))) = true
    rw [witness_bit _ _ h1, witness_bit _ _ h2, CrossWordStripes.no_selected_edge _ _ _ _ he]
    rfl
  simpa [validPins, subset, cap] using independent

/-- Ordinary source-language statement over every 15-bit input. The explicit
    witness is decoded from the columns. No comparison with the hash table is required. -/
theorem wordwise_witness :
    ∃ chosen : Nat → Nat, (∀ w, w < wordCount → validPins w (chosen w) = true) ∧
      (words.map (fun w => card (chosen w))).sum = 7031840 ∧
      (words.map oddCount).sum = 11010048 := by
  refine ⟨witness, valid_witness, ?_, ?_⟩
  · simpa only [words, card_witness] using CrossPackedWordMass.bit_moments.1
  · have eq : words.map oddCount = words.map (CrossPackedWordMass.bitWordCount odds) :=
      List.map_congr_left (fun w hw => card_odd w (List.mem_range.mp hw))
    rw [eq]
    exact CrossPackedWordMass.bit_moments.2

#print axioms valid_witness
#print axioms wordwise_witness
end CrossWordWitness
