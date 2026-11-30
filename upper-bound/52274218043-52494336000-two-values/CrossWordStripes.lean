import cross_kernel

namespace CrossWordStripes
open CrossPinKernel CrossParityCertificate

/-- Put short-word tables in the lower and upper halves of a long-word table.
Only bit 25*w is read for word w. -/
def join (depth low high : Nat) : Nat :=
  let width := 25 * 2^depth
  (low % 2^width) ||| (high <<< width)

theorem read_low (n lo hi w : Nat) (hw : w < 2^n) :
    (join n lo hi).testBit (25*w) = lo.testBit (25*w) := by
  have lt : 25*w < 25*2^n := by omega
  simp [join, Nat.testBit_mod_two_pow, lt, Nat.not_le_of_lt lt]

theorem read_high (n lo hi w : Nat) :
    (join n lo hi).testBit (25*(2^n+w)) = hi.testBit (25*w) := by
  have loBit : ¬ 25*2^n + 25*w < 25*2^n := by omega
  have shift : 25*2^n + 25*w - 25*2^n = 25*w := by omega
  simp [join, Nat.mul_add, Nat.testBit_mod_two_pow, loBit, shift]

def ones : Nat → Nat
  | 0 => 1
  | n+1 => let t := ones n; join n t t

theorem read_ones (n w : Nat) (hw : w < 2^n) :
    (ones n).testBit (25*w) = true := by
  induction n generalizing w with
  | zero =>
    have : w = 0 := by simpa using hw
    subst w
    decide
  | succ n ih =>
    have width : w < 2^n*2 := by simpa [Nat.pow_succ] using hw
    simp only [ones]
    by_cases low : w < 2^n
    · rw [read_low _ _ _ _ low]; exact ih _ low
    · have eq : w = 2^n + (w-2^n) := by omega
      rw [eq, read_high]; exact ih _ (by omega)

/-- Truth table of the j-th input bit on all depth-bit words. -/
def stripe : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
    if j < n then let t := stripe n j; join n t t
    else if j = n then join n 0 (ones n)
    else 0

theorem read_stripe (n j w : Nat) (hj : j < n) (hw : w < 2^n) :
    (stripe n j).testBit (25*w) = w.testBit j := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    have hwidth : w < 2^n*2 := by simpa [Nat.pow_succ] using hw
    by_cases old : j < n
    · simp only [stripe, if_pos old]
      by_cases low : w < 2^n
      · rw [read_low _ _ _ _ low]; exact ih _ old low
      · have eq : w = 2^n + (w-2^n) := by omega
        rw [eq, read_high, Nat.testBit_two_pow_add_gt old]
        exact ih _ old (by omega)
    · have last : j = n := by omega
      subst j
      simp only [stripe, Nat.lt_irrefl, if_false, if_true]
      by_cases low : w < 2^n
      · rw [read_low _ _ _ _ low, Nat.zero_testBit, Nat.testBit_lt_two_pow low]
      · have eq : w = 2^n + (w-2^n) := by omega
        have hw' : w-2^n < 2^n := by omega
        rw [eq, read_high, read_ones _ _ hw', Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow hw']
        rfl

set_option maxHeartbeats 0 in
theorem column_table :
    ((List.range 15).all fun j => bitColumn (j+1) == stripe 15 j) = true := by decide!

theorem coordinate (j w : Nat) (hj : 0 < j ∧ j ≤ 15) (hw : w < wordCount) :
    (bitColumn j).testBit (25*w) = w.testBit (j-1) := by
  have h : j-1 < 15 := by omega
  have table := List.all_eq_true.mp column_table (j-1) (List.mem_range.mpr h)
  have eq : bitColumn (j-1+1) = stripe 15 (j-1) := beq_iff_eq.mp table
  rw [show j-1+1=j by omega] at eq
  rw [eq]; exact read_stripe _ _ _ h hw

theorem row_cons (w j : Nat) (js : List Nat) :
    rowOdd w (j :: js) = (w.testBit (j-1) ^^ rowOdd w js) := by
  unfold rowOdd
  cases bit : w.testBit (j-1) with
  | false => simp [List.filter_cons, bit]
  | true =>
    simp only [List.filter_cons, bit, if_true, List.length_cons, Bool.true_xor]
    let k := (List.filter (fun c : Nat => w.testBit (c-1)) js).length
    change ((k+1)%2 == 1) = !((k%2) == 1)
    by_cases one : k%2 = 1
    · simp [one, show (k+1)%2 = 0 by omega]
    · simp [one, show (k+1)%2 = 1 by omega]

theorem read_row (w : Nat) (hw : w < wordCount) (js : List Nat)
    (labels : ∀ j ∈ js, 0 < j ∧ j ≤ 15) (acc : Nat) :
    (js.foldl (fun x j => x ^^^ bitColumn j) acc).testBit (25*w) =
      (acc.testBit (25*w) ^^ rowOdd w js) := by
  induction js generalizing acc with
  | nil => simp [rowOdd]
  | cons j js ih =>
    rw [List.foldl_cons, ih (fun k hk => labels k (by simp [hk])), Nat.testBit_xor,
      coordinate _ _ (labels j (by simp)) hw, row_cons, Bool.xor_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hub_labels : (hubRows.all fun js =>
    js.all fun j => decide (0 < j ∧ j ≤ 15)) = true := by decide!

/-- A hub's packed odd bit has exactly the meaning of the original wordwise
predicate. This holds for every physical hub and every source word. -/
theorem hub_odd (w : Nat) (hw : w < wordCount) (row : List Nat) (hr : row ∈ hubRows) :
    (row.foldl (fun x j => x ^^^ bitColumn j) 0).testBit (25*w) = rowOdd w row := by
  have labels := List.all_eq_true.mp hub_labels row hr
  have h := read_row w hw row (fun j hj => of_decide_eq_true
    (List.all_eq_true.mp labels j hj)) 0
  simpa using h

def selected (w i : Nat) : Bool := pins[i]!.testBit (25*w)

private theorem subset_at (ps os : List Nat) (s : Nat)
    (checked : (ps.zip os).all (fun (p,o) => p &&& o == p && o &&& s == o) = true)
    (i : Nat) (hp : i < ps.length) (ho : i < os.length) :
    ps[i]! &&& os[i]! = ps[i]! := by
  induction ps generalizing os i with
  | nil => simp at hp
  | cons p ps ih =>
    cases os with
    | nil => simp at ho
    | cons o os =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at checked
      cases i with
      | zero => simpa only [List.getElem!_cons_zero] using checked.1.1
      | succ i =>
        simpa only [List.getElem!_cons_succ] using ih os checked.2 i (by simpa using hp) (by simpa using ho)

theorem selected_is_odd (w i : Nat) (hw : w < wordCount) (hi : i < 672)
    (pin : selected w i = true) : rowOdd w hubRows[i]! = true := by
  have hp : i < pins.length := by rw [compatible.1]; exact hi
  have ho : i < odds.length := by rw [compatible.2.1]; exact hi
  have hr : i < hubRows.length := by simpa [odds] using ho
  have psub := subset_at pins odds slots compatible.2.2 i hp ho
  have hbit := congrArg (fun x : Nat => x.testBit (25*w)) psub
  have hpbit : pins[i]!.testBit (25*w) = true := pin
  simp only [Nat.testBit_and, hpbit, Bool.true_and] at hbit
  rw [getElem!_pos odds i ho] at hbit
  rw [getElem!_pos hubRows i hr]
  rw [← hub_odd w hw _ (List.getElem_mem hr)]
  simpa only [odds, List.getElem_map] using hbit

theorem no_selected_edge (w u v c : Nat) (edge : (u,v,c) ∈ edges) :
    (selected w u && selected w (partSize+v)) = false := by
  have entry := List.all_eq_true.mp independent (u,v,c) edge
  have mask : pins[u]! &&& pins[partSize+v]! = 0 := beq_iff_eq.mp entry
  have bit := congrArg (fun x : Nat => x.testBit (25*w)) mask
  simpa only [selected, Nat.testBit_and, Nat.zero_testBit] using bit

#print axioms coordinate
#print axioms hub_odd
#print axioms selected_is_odd
#print axioms no_selected_edge

end CrossWordStripes
