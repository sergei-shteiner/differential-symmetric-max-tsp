import cross_kernel
open CrossPinKernel
namespace CrossPackedWordMass

def digit : Nat → Nat → Nat
  | 0, x => x % radix
  | w+1, x => digit w (x / radix)

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => x % radix :: digits n (x/radix)

theorem word_list (n x : Nat) :
    (List.range n).map (fun w => digit w x) = digits n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, digit, digits]
    rw [ih]

theorem split_column (n x : Nat) (short : x < radix^n) :
    encodeDigits radix (digits n x) = x := by
  induction n generalizing x with
  | zero =>
    simp at short
    change 0 = x
    omega
  | succ n ih =>
    have h : x/radix < radix^n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
      simpa only [Nat.pow_succ] using short)
    change x%radix + radix * encodeDigits radix (digits n (x/radix)) = x
    rw [ih _ h, Nat.mod_add_div]

def mask : Nat → Nat
  | 0 => 0
  | n+1 => 1 + radix * mask n

theorem mask_identity (n : Nat) : (radix-1)*mask n + 1 = radix^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ← ih]
    change 33554431 * (1+33554432*mask n) + 1 = (33554431*mask n + 1)*33554432
    omega

theorem slots_eq : slots = mask numWords := by
  unfold slots
  rw [← mask_identity, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]

theorem mask_lt (n : Nat) : mask n < radix^n := by
  rw [← mask_identity]
  change mask n < 33554431 * mask n + 1
  omega

theorem div_and (x y : Nat) : (x &&& y) / radix = x / radix &&& y / radix := by
  unfold radix
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

theorem mod_and (x y : Nat) : (x &&& y) % radix = x % radix &&& y % radix := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [radix, Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (j < 25) <;> simp

private theorem peel (n x : Nat) (subset : x &&& mask (n+1) = x) :
    x % radix ≤ 1 ∧ x / radix &&& mask n = x / radix := by
  have head := congrArg (· % radix) subset
  have tail := congrArg (· / radix) subset
  change (x &&& mask (n+1)) % radix = x % radix at head
  change (x &&& mask (n+1)) / radix = x / radix at tail
  rw [mod_and, mask, Nat.add_mul_mod_self_left] at head
  rw [div_and, mask, Nat.add_mul_div_left _ _ (by decide)] at tail
  have headBound := Nat.and_le_right (n := x%radix) (m := 1%radix)
  rw [head] at headBound
  exact ⟨headBound, by simpa only [show 1/radix=0 from rfl, Nat.zero_add] using tail⟩

theorem column_cap (n x : Nat) (subset : x &&& mask n = x) :
    (digits n x).sum ≤ n := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    have ⟨head, tail⟩ := peel n x subset
    have tailBound := ih (x/radix) tail
    change x%radix + (digits n (x/radix)).sum ≤ n+1
    omega

theorem digit_cap (n w x : Nat) (hw : w < n) (subset : x &&& mask n = x) :
    digit w x ≤ 1 := by
  induction n generalizing w x with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := peel n x subset
    cases w with
    | zero => exact head
    | succ w => exact ih w (x/radix) (by omega) tail

theorem digit_div (w x : Nat) : digit w x = x / radix^w % radix := by
  induction w generalizing x with
  | zero => simp [digit]
  | succ w ih =>
    rw [digit, ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm radix]

theorem digit_bit (n w x : Nat) (hw : w < n) (subset : x &&& mask n = x) :
    digit w x = if x.testBit (25*w) then 1 else 0 := by
  have cap := digit_cap n w x hw subset
  have low : digit w x % 2 = x / 2^(25*w) % 2 := by
    rw [digit_div, Nat.mod_mod_of_dvd _ (show 2 ∣ radix from by decide)]
    simp only [radix, Nat.pow_mul]
  rw [Nat.testBit_to_div_mod, ← low]
  split <;> simp_all <;> omega

def wordCount (cols : List Nat) (w : Nat) : Nat :=
  (cols.map (digit w)).sum

/-- Count columns whose bit for the requested word is set. -/
def bitWordCount (cols : List Nat) (w : Nat) : Nat :=
  (cols.filter (fun x => x.testBit (25*w))).length

theorem count_bits (n w : Nat) (cols : List Nat) (hw : w < n)
    (valid : ∀ x ∈ cols, x &&& mask n = x) : wordCount cols w = bitWordCount cols w := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    have digit_value := digit_bit n w x hw (valid x (by simp))
    have tail := ih (fun y hy => valid y (by simp [hy]))
    change digit w x + wordCount xs w = ((x :: xs).filter _).length
    rw [digit_value, tail, List.filter_cons]
    cases x.testBit (25*w) <;> simp [bitWordCount, Nat.add_comm]

private theorem sum_functions (ws : List Nat) (f g : Nat → Nat) :
    (ws.map (fun w => f w + g w)).sum = (ws.map f).sum + (ws.map g).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem transpose (n : Nat) (cols : List Nat) :
    ((List.range n).map (wordCount cols)).sum = (cols.map (fun x => (digits n x).sum)).sum := by
  induction cols with
  | nil =>
    generalize List.range n = ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change 0 + (ws.map (wordCount [])).sum = _
      exact (Nat.zero_add _).trans ih
  | cons x xs ih =>
    change ((List.range n).map (fun w => digit w x + wordCount xs w)).sum =
      (digits n x).sum + (xs.map (fun a => (digits n a).sum)).sum
    rw [sum_functions, word_list, ih]

theorem total_cap (n : Nat) (cols : List Nat) (valid : ∀ x ∈ cols, x &&& mask n = x) :
    (cols.map (fun x => (digits n x).sum)).sum ≤ cols.length*n := by
  induction cols with
  | nil => simp
  | cons x xs ih =>
    have cap := column_cap n x (valid x (by simp))
    have tail := ih (fun y hy => valid y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem mass_congruent (n : Nat) (cols : List Nat) (valid : ∀ x ∈ cols, x &&& mask n = x) :
    cols.sum % (radix-1) = (cols.map (fun x => (digits n x).sum)).sum % (radix-1) := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    have sub := valid x (by simp)
    have short := Nat.and_le_right (n := x) (m := mask n)
    rw [sub] at short
    have enc := split_column n x (Nat.lt_of_le_of_lt short (mask_lt n))
    have congr := digit_mass_mod radix (by decide) (digits n x)
    rw [enc] at congr
    have tail := ih (fun y hy => valid y (by simp [hy]))
    simp only [List.sum_cons, List.map_cons]
    rw [Nat.add_mod, congr, tail, ← Nat.add_mod]

theorem unpack_total (n : Nat) (cols : List Nat) (valid : ∀ x ∈ cols, x &&& mask n = x)
    (fits : cols.length*n < radix-1) :
    ((List.range n).map (wordCount cols)).sum = cols.sum % (radix-1) := by
  rw [transpose, mass_congruent n cols valid]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (total_cap n cols valid) fits)).symm

private theorem compatible_subsets (ps os : List Nat) (s : Nat)
    (len : ps.length = os.length)
    (all : (ps.zip os).all (fun (p,o) => p &&& o == p && o &&& s == o) = true) :
    (∀ p ∈ ps, p &&& s = p) ∧ (∀ o ∈ os, o &&& s = o) := by
  induction ps generalizing os with
  | nil =>
    have empty : os = [] := List.length_eq_zero.mp (by simpa using len.symm)
    simp [empty]
  | cons p ps ih =>
    cases os with
    | nil => simp at len
    | cons o os =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
      have rest := ih os (by simpa using len) all.2
      have pin : p &&& s = p := by
        calc p &&& s = (p &&& o) &&& s := congrArg (· &&& s) all.1.1.symm
             _ = p := by rw [Nat.and_assoc, all.1.2, all.1.1]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨pin,rest.1⟩,⟨all.1.2,rest.2⟩⟩

theorem column_masks :
    (∀ x ∈ pins, x &&& mask numWords = x) ∧ (∀ x ∈ odds, x &&& mask numWords = x) := by
  obtain ⟨np,no,valid⟩ := compatible
  have masks := compatible_subsets pins odds slots (np.trans no.symm) valid
  rw [slots_eq] at masks
  exact masks

theorem unpacked_moments :
    ((List.range numWords).map (wordCount pins)).sum = 7031840 ∧
    ((List.range numWords).map (wordCount odds)).sum = 11010048 := by
  obtain ⟨np,no,valid⟩ := compatible
  have masks := column_masks
  rw [unpack_total numWords pins masks.1 (by rw [np]; exact lane_bound),
      unpack_total numWords odds masks.2 (by rw [no]; exact lane_bound)]
  exact ⟨pin_moment,odd_moment⟩

theorem bit_moments :
    ((List.range numWords).map (bitWordCount pins)).sum = 7031840 ∧
    ((List.range numWords).map (bitWordCount odds)).sum = 11010048 := by
  have transfer (cols : List Nat) (h : ∀ x ∈ cols, x &&& mask numWords = x) :
      (List.range numWords).map (wordCount cols) = (List.range numWords).map (bitWordCount cols) :=
    List.map_congr_left (fun w hw => count_bits numWords w cols (List.mem_range.mp hw) h)
  rw [← transfer pins column_masks.1, ← transfer odds column_masks.2]
  exact unpacked_moments

theorem count_bound (n w : Nat) (cols : List Nat) (hw : w<n)
    (valid : ∀ x ∈ cols, x &&& mask n = x) : wordCount cols w ≤ cols.length := by
  rw [count_bits n w cols hw valid]
  apply List.length_filter_le

private theorem split_sum (cols : List Nat) :
    cols.sum = wordCount cols 0 + radix * (cols.map (· / radix)).sum := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    have source := Nat.mod_add_div x radix
    change x + xs.sum = (x%radix+wordCount xs 0) + radix * (x/radix + (xs.map (· / radix)).sum)
    rw [Nat.mul_add]
    omega

private theorem shifted_count (cols : List Nat) (w : Nat) :
    wordCount (cols.map (· / radix)) w = wordCount cols (w+1) := by
  simp only [wordCount, List.map_map, Function.comp_def, digit]

private theorem no_carry (n w offset : Nat) (cols : List Nat) (hw : w<n)
    (fits : offset + cols.length < radix)
    (valid : ∀ x ∈ cols, x &&& mask n = x) :
    digit w (offset * mask n + cols.sum) = offset + wordCount cols w := by
  induction n generalizing w cols with
  | zero => omega
  | succ n ih =>
    have lo := count_bound (n+1) 0 cols (by omega) valid
    have low : offset + wordCount cols 0 < radix := by omega
    have eqn : offset * mask (n+1) + cols.sum =
        (offset + wordCount cols 0) + radix * (offset * mask n + (cols.map (· / radix)).sum) := by
      rw [mask, Nat.mul_add, Nat.mul_one, Nat.mul_add, split_sum cols]
      rw [← Nat.mul_assoc offset, Nat.mul_comm offset radix, Nat.mul_assoc]
      omega
    have next : ∀ x ∈ cols.map (· / radix), x &&& mask n = x := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (peel n y (valid y hy)).2
    rw [eqn]
    cases w with
    | zero => rw [digit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
    | succ w =>
      rw [digit, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt low, Nat.zero_add]
      rw [ih w _ (by omega) (by simpa using fits) next, shifted_count]

private theorem digit_and (w x y : Nat) : digit w (x &&& y) = digit w x &&& digit w y := by
  induction w generalizing x y with
  | zero => exact mod_and x y
  | succ w ih =>
    simp only [digit, div_and, ih]

private theorem digit_zero (w : Nat) : digit w 0 = 0 := by
  simp [digit_div]

set_option maxRecDepth 5000 in
theorem cap_from_mask (n w : Nat) (cols : List Nat) (hw : w<n) (plen : cols.length = 672)
    (valid : ∀ x ∈ cols, x &&& mask n = x)
    (flagsEq : ((687*mask n + cols.sum) &&& (1024*mask n)) = 0) :
    bitWordCount cols w ≤ 336 := by
  have flags := congrArg (digit w) flagsEq
  rw [digit_and, digit_zero] at flags
  have main := no_carry n w 687 cols hw (by rw [plen]; decide) valid
  have flag := no_carry n w 1024 [] hw (by decide) (by simp)
  simp only [wordCount, List.map_nil, List.sum_nil, Nat.add_zero] at flag
  rw [main, flag] at flags
  have b := count_bound n w cols hw valid
  rw [plen] at b
  have checked : ∀ x : Fin 673, (687+x.val &&& 1024) = 0 → x.val ≤ 336 := by decide
  rw [← count_bits n w cols hw valid]
  exact checked ⟨wordCount cols w,by omega⟩ flags

/-- Every word selects at most 336 of the 672 vertices in the packed pin columns. -/
theorem per_word_bit_cap (w : Nat) (hw : w < numWords) : bitWordCount pins w ≤ 336 := by
  apply cap_from_mask numWords w pins hw compatible.1 column_masks.1
  rw [← slots_eq]
  exact per_word_cap

#print axioms per_word_bit_cap

#print axioms bit_moments
#print axioms unpacked_moments
end CrossPackedWordMass
