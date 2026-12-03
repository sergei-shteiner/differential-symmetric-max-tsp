import BitBounds
import Mathlib.Data.Nat.Size

/-! Clearing rational denominators directly on little-endian bit strings.
For entry e the multiplier is the product of all *other* denominators.
This eliminates big-integer division from preprocessing. The cost counted
here is the number of constant-size one-bit instructions of the arithmetic
and word traversals; the input is a matrix of binary numerators/denominators. -/
namespace RationalBitPreparation
open RationalInput Finset

abbrev Word := List Bool
abbrev Run := Word × ℕ

def value : Word → ℕ
  | [] => 0
  | b::bs => b.toNat + 2 * value bs

private def fullAdd (x y c : Bool) : Bool × Bool :=
  let xy := xor x y
  (xor xy c, (x && y) || (xy && c))

private theorem fullAdd_spec (x y c : Bool) :
    (fullAdd x y c).1.toNat + 2*(fullAdd x y c).2.toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

/-- Add a carry into a single remaining input, in one pass. Each cell has
a full adder, branch, and output digit. One unit is a Boolean operation or
a word-cell operation; twelve units cover one full-adder iteration. -/
private def carry : Word → Bool → Run
  | [], c => (if c then [true] else [], 1)
  | x::xs, c =>
    let digit := fullAdd x false c
    let tail := carry xs digit.2
    (digit.1 :: tail.1, 12 + tail.2)

private theorem carry_spec (xs : Word) (c : Bool) :
    value (carry xs c).1 = value xs + c.toNat ∧
    (carry xs c).1.length ≤ xs.length + 1 ∧ (carry xs c).2 ≤ 12*xs.length+1 := by
  induction xs generalizing c with
  | nil => cases c <;> decide
  | cons x xs ih =>
    obtain ⟨eq,sz,t⟩ := ih (fullAdd x false c).2
    have d := fullAdd_spec x false c
    simp only [carry, value, List.length_cons, eq] at *
    refine ⟨?_, by omega, by omega⟩
    simp only [Bool.toNat_false, Nat.add_zero] at d
    omega

def add : Word → Word → Bool → Run
  | [], ys, c => carry ys c
  | x::xs, [], c => carry (x::xs) c
  | x::xs, y::ys, c =>
    let digit := fullAdd x y c
    let tail := add xs ys digit.2
    (digit.1 :: tail.1, 12 + tail.2)

theorem add_spec (xs ys : Word) (c : Bool) :
    value (add xs ys c).1 = value xs + value ys + c.toNat ∧
    (add xs ys c).1.length ≤ max xs.length ys.length + 1 ∧
    (add xs ys c).2 ≤ 12 * max xs.length ys.length + 1 := by
  induction xs generalizing ys c with
  | nil => simpa [add,value] using carry_spec ys c
  | cons x xs ih =>
    cases ys with
    | nil => simpa only [add, value, Nat.add_zero, List.length_nil, Nat.max_zero] using carry_spec (x::xs) c
    | cons y ys =>
      obtain ⟨eq,sz,t⟩ := ih ys (fullAdd x y c).2
      have d := fullAdd_spec x y c
      simp only [add, value, eq, List.length_cons, Nat.succ_eq_add_one] at *
      omega

/-- Binary schoolbook multiplication, with the shorter input not required
to be in either position. Shifting prepends a zero bit in constant work. -/
def multiply : Word → Word → Run
  | [], _ => ([], 1)
  | x::xs, ys =>
    let tail := multiply xs ys
    let shifted := false :: tail.1
    if x then
      let out := add ys shifted false
      (out.1, 3 + tail.2 + out.2)
    else (shifted, 3 + tail.2)

theorem multiply_spec (a b : Word) :
    value (multiply a b).1 = value a * value b ∧
    (multiply a b).1.length ≤ b.length + 2*a.length ∧
    (multiply a b).2 ≤ 16*(a.length+1)*(b.length+2*a.length+2) := by
  induction a with
  | nil => simp [multiply,value]; omega
  | cons x xs ih =>
    obtain ⟨eq,sz,t⟩ := ih
    have both := add_spec b (false::(multiply xs b).1) false
    simp only [value, Bool.toNat_false, zero_add, Nat.add_zero, List.length_cons] at both
    have limit : max b.length ((multiply xs b).1.length+1) ≤ b.length+2*xs.length+1 := by omega
    obtain ⟨ab,aw,ac⟩ := both
    cases x <;> simp only [multiply, if_false, if_true, value, Bool.toNat_false, Bool.toNat_true,
      zero_add, List.length_cons, eq, ab, Bool.false_eq_true, reduceIte]
    · refine ⟨by ring, by omega, ?_⟩
      nlinarith only [t, Nat.zero_le xs.length, Nat.zero_le b.length]
    · refine ⟨by ring, by omega, ?_⟩
      nlinarith only [ac, t, limit, Nat.zero_le xs.length, Nat.zero_le b.length]

def volume : List Word → ℕ
  | [] => 0
  | x::xs => x.length + 1 + volume xs

def product : List Word → Run
  | [] => ([true], 1)
  | x::xs =>
    let tail := product xs
    let out := multiply x tail.1
    (out.1, tail.2 + out.2 + 1)

theorem product_spec (xs : List Word) :
    value (product xs).1 = (xs.map value).prod ∧
    (product xs).1.length ≤ 2*volume xs+1 ∧
    (product xs).2 ≤ 64*(volume xs+1)^2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨eq,sz,t⟩ := ih
    obtain ⟨eq',sz',t'⟩ := multiply_spec x (product xs).1
    simp only [product, volume, List.map_cons, List.prod_cons, eq', eq]
    refine ⟨trivial, by omega, ?_⟩
    have high := Nat.mul_le_mul_left (16*(x.length+1))
      (show (product xs).1.length + 2*x.length+2 ≤ 2*volume xs+1+2*x.length+2 by omega)
    nlinarith only [t,t',high,Nat.zero_le x.length,Nat.zero_le (volume xs),
      Nat.zero_le (x.length*volume xs)]

structure Fraction where
  negative : Bool
  num : Word
  den : Word

abbrev SignedWord := Bool × Word

def signedValue (a : SignedWord) : ℤ :=
  if a.1 then -(value a.2 : ℤ) else value a.2

def encode (q : ℚ) : Fraction :=
  ⟨decide (q.num < 0), q.num.natAbs.bits, q.den.bits⟩

private theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | z => simp [value]
  | f b n h ih =>
    rw [Nat.bits_append_bit _ _ h, value, ih, Nat.bit_val]
    cases b <;> simp [Nat.add_comm]

private theorem length_bits (n : ℕ) : n.bits.length ≤ digits n := by
  rw [Nat.size_eq_bits_len, Nat.size_le]
  by_cases z : n=0
  · subst n; positivity
  · exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)

private theorem num_encode (q : ℚ) : signedValue ((encode q).negative, (encode q).num) = q.num := by
  simp only [signedValue, encode, value_bits, decide_eq_true_eq]
  by_cases h : q.num < 0
  · simp [h, Int.natCast_natAbs, abs_of_neg h]
  · simp [h, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)]

private theorem volume_append (a b : List Word) : volume (a ++ b) = volume a + volume b := by
  induction a with
  | nil => simp [volume]
  | cons x a ih => simp [volume, ih, Nat.add_assoc]

def inputVolume : List Fraction → ℕ
  | [] => 0
  | a::xs => a.num.length + a.den.length + 2 + inputVolume xs

private theorem denVolume (xs : List Fraction) : volume (xs.map Fraction.den) ≤ inputVolume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, volume, inputVolume]; omega

private theorem wordCount (xs : List Word) : xs.length ≤ volume xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, volume]; omega

/-- Prefix denominators are kept in reverse order. Copying their list
spine and projecting the suffix both take a linear pass. The numerator is
the first factor; the output retains the original sign bit. The empty
product in product handles a one-entry matrix. -/
def clearRows : List Word → List Fraction → List SignedWord × ℕ
  | _, [] => ([], 1)
  | before, a::xs =>
    let row := product (a.num :: (before ++ xs.map Fraction.den))
    let tail := clearRows (a.den::before) xs
    ((a.negative, row.1)::tail.1, row.2 + tail.2 + 8*(before.length+xs.length+1))

theorem clearRows_cost (before : List Word) (xs : List Fraction) (U : ℕ)
    (room : volume before + inputVolume xs ≤ U) :
    (clearRows before xs).2 ≤ xs.length * (80*(U+1)^2) + 1 := by
  induction xs generalizing before with
  | nil => simp [clearRows]
  | cons a xs ih =>
    have newRoom : volume (a.den::before) + inputVolume xs ≤ U := by
      simp only [volume,inputVolume] at *; omega
    have later := ih _ newRoom
    have part : volume (a.num :: (before ++ xs.map Fraction.den)) ≤ U := by
      have := denVolume xs
      simp only [volume,volume_append,inputVolume] at *; omega
    have first := (product_spec (a.num :: (before ++ xs.map Fraction.den))).2.2
    have limit : 64*(volume (a.num :: (before ++ xs.map Fraction.den))+1)^2 ≤ 64*(U+1)^2 := by gcongr
    have pre := wordCount before
    have tailCount : xs.length ≤ inputVolume xs := by
      have c := wordCount (xs.map Fraction.den)
      simp only [List.length_map] at c
      exact c.trans (denVolume xs)
    have scans : before.length + xs.length + 1 ≤ U := by simp only [inputVolume] at room; omega
    simp only [clearRows, List.length_cons, Nat.add_mul, one_mul]
    nlinarith only [first.trans limit, later, scans, Nat.zero_le U]

private theorem clearRows_values (before : List Word) (xs : List Fraction)
    (positive : ∀ a ∈ xs, 0 < value a.den) :
    let D := (before.map value).prod * ((xs.map (fun a => value a.den)).prod)
    (clearRows before xs).1.map signedValue =
      xs.map (fun a => signedValue (a.negative, a.num) * (D / value a.den : ℕ)) := by
  induction xs generalizing before with
  | nil => rfl
  | cons a xs ih =>
    dsimp only
    let B := (before.map value).prod
    let R := (xs.map (fun a => value a.den)).prod
    let D := B * (value a.den * R)
    have next : (value a.den * B) * R = D := by dsimp [D]; ring
    have slot : D / value a.den = B * R := by
      have h : D = (B*R)*value a.den := by dsimp [D]; ring
      rw [h, Nat.mul_div_cancel _ (positive a (.head _))]
    have row := (product_spec (a.num :: (before ++ xs.map Fraction.den))).1
    simp only [List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_map,Function.comp_def] at row
    change value (product _).1 = value a.num * (B*R) at row
    have tail := ih (a.den::before) (fun b hb => positive b (.tail a hb))
    simp only [List.map_cons, List.prod_cons] at tail
    change (clearRows (a.den::before) xs).1.map signedValue =
      xs.map (fun b => signedValue (b.negative,b.num) * (value a.den * B * R / value b.den : ℕ)) at tail
    rw [next] at tail
    change signedValue (a.negative, (product _).1) :: (clearRows (a.den::before) xs).1.map signedValue =
      (signedValue (a.negative,a.num) * (D / value a.den : ℕ)) ::
        xs.map (fun b => signedValue (b.negative,b.num) * (D / value b.den : ℕ))
    rw [tail, slot]
    simp only [signedValue, row, Nat.cast_mul]
    split <;> ring_nf

private theorem volume_map {A : Type*} (f : A → Fraction) (xs : List A) :
    inputVolume (xs.map f) = (xs.map (fun x => (f x).num.length+(f x).den.length+2)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [inputVolume, ih]

/-- Supply the binary entries in any physical ordering of the square
matrix. Each output is the signed integer used by the production solver.
The bound counts one-bit arithmetic and word/list cells visited while
clearing all denominators, including construction of each factor list. -/
theorem prepare_matrix {n : ℕ} (w : Instance n) (keys : List (Fin n × Fin n))
    (distinct : keys.Nodup) (complete : keys.toFinset = univ) :
    let S := TransferBitBounds.inputBits w
    let coded := keys.map (fun e => encode (w e.1 e.2))
    let out := clearRows [] coded
    out.1.map signedValue = keys.map (fun e => integerEdge w (denominator w) e.1 e.2) ∧
      out.2 ≤ 160*S*(2*S+1)^2+1 := by
  let S := TransferBitBounds.inputBits w
  let coded := keys.map (fun e => encode (w e.1 e.2))
  have decodeDen (e : Fin n × Fin n) : value (encode (w e.1 e.2)).den = (w e.1 e.2).den := value_bits _
  have pos : ∀ a ∈ coded, 0 < value a.den := by
    intro a ha; obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha; rw [decodeDen]; exact Rat.den_pos _
  have eq := clearRows_values [] coded pos
  simp only [List.map_nil, List.prod_nil, one_mul] at eq
  have prodDen : (coded.map (fun a => value a.den)).prod = denominator w := by
    rw [show coded.map (fun a => value a.den) = keys.map (fun e => (w e.1 e.2).den) by
      simp only [coded,List.map_map,Function.comp_def,decodeDen]]
    rw [← List.prod_toFinset _ distinct, complete]; rfl
  constructor
  · rw [eq,prodDen]
    simp only [coded, List.map_map, Function.comp_def, num_encode, decodeDen]
    apply List.map_congr_left
    intro e _
    simp [integerEdge, e.1.isLt,e.2.isLt]
  · have room : inputVolume coded ≤ 2*S := by
      unfold coded
      rw [volume_map, ← List.sum_toFinset _ distinct, complete]
      have entry (e : Fin n × Fin n) :
          (encode (w e.1 e.2)).num.length + (encode (w e.1 e.2)).den.length + 2 ≤
            2*(digits (w e.1 e.2).num.natAbs + digits (w e.1 e.2).den) := by
        have a := length_bits (w e.1 e.2).num.natAbs
        have b := length_bits (w e.1 e.2).den
        simp only [encode]; unfold digits at *; omega
      have total := sum_le_sum (s := (univ : Finset (Fin n × Fin n))) (fun e _ => entry e)
      simpa only [← mul_sum, sum_add_distrib, S, TransferBitBounds.inputBits, numeratorBits,
        denominatorBits] using total
    have rows : coded.length ≤ 2*S := by
      have c := wordCount (coded.map Fraction.den)
      simp only [List.length_map] at c
      exact c.trans ((denVolume _).trans room)
    have cost := clearRows_cost [] coded (2*S) (by simpa [volume] using room)
    have coarse := Nat.mul_le_mul_right (80*(2*S+1)^2) rows
    change (clearRows [] coded).2 ≤ 160*S*(2*S+1)^2+1
    nlinarith only [cost, coarse]

end RationalBitPreparation
#print axioms RationalBitPreparation.add_spec
#print axioms RationalBitPreparation.multiply_spec
#print axioms RationalBitPreparation.product_spec

#print axioms RationalBitPreparation.prepare_matrix
