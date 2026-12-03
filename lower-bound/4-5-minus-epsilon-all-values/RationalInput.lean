import TourAlgorithm
import LayerMatching

/-! A complete symmetric instance is entered as a finite matrix of arbitrary
rational numbers. The executable conversion uses a single positive common
denominator, so it preserves tour comparisons with signed costs. -/
namespace RationalInput
open Finset TourAlgorithm PathSplice
open scoped BigOperators

abbrev Instance (n : Nat) := Fin n → Fin n → ℚ

def denominator {n : Nat} (w : Instance n) : Nat :=
  ∏ e : Fin n × Fin n, (w e.1 e.2).den

def integerEdge {n : Nat} (w : Instance n) (D : Nat) (i j : Nat) : Int :=
  if hi : i < n then
    if hj : j < n then
      let v := w ⟨i,hi⟩ ⟨j,hj⟩
      v.num * (D / v.den : Nat)
    else 0
  else 0

def rationalEdge {n : Nat} (w : Instance n) (i j : Nat) : ℚ :=
  if hi : i < n then
    if hj : j < n then w ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

theorem positive_denominator {n : Nat} (w : Instance n) : 0 < denominator w :=
  Finset.prod_pos fun i _ => (w i.1 i.2).den_pos

/-- The nonnegative magnitudes of a numerator and a denominator are charged
their binary digit lengths, including one digit for zero. -/
def digits (k : Nat) := k.log2+1

def denominatorBits {n : Nat} (w : Instance n) : Nat :=
  ∑ e : Fin n × Fin n, digits (w e.1 e.2).den

def numeratorBits {n : Nat} (w : Instance n) : Nat :=
  ∑ e : Fin n × Fin n, digits (w e.1 e.2).num.natAbs

private theorem fits (k : Nat) : k < 2 ^ digits k := by
  by_cases z : k=0
  · subst k; positivity
  · exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)

theorem denominator_size {n : Nat} (w : Instance n) : denominator w ≤ 2 ^ denominatorBits w := by
  unfold denominator denominatorBits
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => (fits _).le)

/-- Clearing all denominators keeps every integer coefficient within a
binary length linear in the total digits used for the input coefficients. -/
theorem integer_size {n : Nat} (w : Instance n) (i j : Nat) :
    (integerEdge w (denominator w) i j).natAbs < 2 ^ (denominatorBits w + numeratorBits w) := by
  by_cases hi : i<n <;> by_cases hj : j<n <;> simp only [integerEdge, hi,hj, ↓reduceDIte,
    Int.natAbs_zero, Int.natAbs_mul, Int.natAbs_ofNat] <;> try positivity
  let e : Fin n × Fin n := (⟨i,hi⟩,⟨j,hj⟩)
  let v := w e.1 e.2
  have one : digits v.num.natAbs ≤ numeratorBits w := single_le_sum
    (f := fun a : Fin n × Fin n => digits (w a.1 a.2).num.natAbs) (fun _ _ => Nat.zero_le _) (mem_univ e)
  have num : v.num.natAbs < 2^numeratorBits w := (fits _).trans_le (Nat.pow_le_pow_right (by decide) one)
  rw [pow_add]
  calc v.num.natAbs * (denominator w / v.den) ≤ v.num.natAbs * (2^denominatorBits w) :=
         Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans (denominator_size w))
       _ < (2^numeratorBits w) * (2^denominatorBits w) :=
         Nat.mul_lt_mul_of_pos_right num (by positivity)
       _ = _ := Nat.mul_comm _ _

theorem scale_edge {n : Nat} (w : Instance n) (i j : Nat) :
    (integerEdge w (denominator w) i j : ℚ) = (denominator w : ℚ) * rationalEdge w i j := by
  by_cases hi : i<n <;> by_cases hj : j<n <;> simp only [integerEdge, rationalEdge, hi,hj,
    ↓reduceDIte,Int.cast_zero,mul_zero]
  let e : Fin n × Fin n := (⟨i,hi⟩,⟨j,hj⟩)
  let v := w e.1 e.2
  have dv : v.den ∣ denominator w := dvd_prod_of_mem (fun a : Fin n × Fin n => (w a.1 a.2).den) (mem_univ e)
  have he : (((denominator w / v.den : Nat) : ℚ) * (v.den : ℚ)) = (denominator w : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel dv
  have rat := Rat.num_div_den v
  have dz : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have num : (v.num : ℚ) = v * v.den := (div_eq_iff dz).mp rat
  change ((v.num * (↑(denominator w / v.den) : Int) : Int) : ℚ) = _ * v
  rw [Int.cast_mul,Int.cast_natCast,num,← he]
  ring

theorem symmetry {n : Nat} (w : Instance n) (sym : ∀ i j, w i j = w j i) (D : Nat) :
    ∀ i j, integerEdge w D i j = integerEdge w D j i := by
  intro i j
  by_cases hi : i<n <;> by_cases hj : j<n <;> simp [integerEdge,hi,hj,sym]

def walkQ (w : Nat → Nat → ℚ) (a : Nat) : List Nat → Nat → ℚ
  | [], b => w a b
  | x :: xs, b => w a x + walkQ w x xs b

def score {n : Nat} (w : Instance n) : List Nat → ℚ
  | [] => 0
  | a :: xs => walkQ (rationalEdge w) a xs a

theorem scale_tour {n : Nat} (w : Instance n) (xs : List Nat) :
    (cycleCost (integerEdge w (denominator w)) xs : ℚ) = (denominator w : ℚ)*score w xs := by
  have hw (a b : Nat) (ys : List Nat) :
      (walk (integerEdge w (denominator w)) a ys b : ℚ) =
      (denominator w : ℚ)*walkQ (rationalEdge w) a ys b := by
    induction ys generalizing a with
    | nil => exact scale_edge w a b
    | cons i ys ih => simp only [walk,walkQ,Int.cast_add,scale_edge,ih,mul_add]
  cases xs with
  | nil => simp [cycleCost,score]
  | cons a xs => exact hw a a xs

def longest {n : Nat} (w : Instance n) := exact (integerEdge w (denominator w)) (List.range n)
def shortest {n : Nat} (w : Instance n) := low (integerEdge w (denominator w)) (List.range n)

theorem extrema {n : Nat} (w : Instance n) (t : Tour (List.range n)) :
    score w (shortest w).val ≤ score w t.val ∧ score w t.val ≤ score w (longest w).val := by
  let z := integerEdge w (denominator w)
  have a := low_min z (List.range n) t
  have b := exact_max z (List.range n) t
  have dp : (0 : ℚ) < denominator w := by exact_mod_cast positive_denominator w
  constructor
  · apply le_of_mul_le_mul_left _ dp
    rw [← scale_tour, ← scale_tour]; exact_mod_cast a
  · apply le_of_mul_le_mul_left _ dp
    rw [← scale_tour, ← scale_tour]; exact_mod_cast b

/-- Transport the integer ratio certificate back to the exact input units. -/
theorem lift_ratio {n : Nat} (w : Instance n) (t : Tour (List.range n))
    (a b : Nat) (bp : 0 < b)
    (bound : let z := integerEdge w (denominator w)
             (a : Int)*cycleCost z (longest w).val + ((b : Int)-a)*cycleCost z (shortest w).val
               ≤ (b : Int)*cycleCost z t.val) :
    score w (shortest w).val + (a : ℚ)/b * (score w (longest w).val - score w (shortest w).val)
      ≤ score w t.val := by
  let z := integerEdge w (denominator w)
  have h : (a : ℚ)*(cycleCost z (longest w).val : ℚ) + ((b : ℚ)-a)*(cycleCost z (shortest w).val : ℚ)
      ≤ (b : ℚ)*(cycleCost z t.val : ℚ) := by exact_mod_cast bound
  dsimp only [z] at h
  simp only [scale_tour] at h
  have dpos : (0 : ℚ) < denominator w := by exact_mod_cast positive_denominator w
  have bpos : (0 : ℚ) < b := by exact_mod_cast bp
  have sc : (a : ℚ)*score w (longest w).val + ((b : ℚ)-a)*score w (shortest w).val
      ≤ (b : ℚ)*score w t.val := by
    apply le_of_mul_le_mul_left _ dpos
    linarith only [h]
  calc _ = ((a : ℚ)*score w (longest w).val + ((b : ℚ)-a)*score w (shortest w).val)/b := by
             field_simp
             ring
       _ ≤ _ := (div_le_iff₀ bpos).mpr (by linarith only [sc])

end RationalInput
#print axioms RationalInput.positive_denominator
#print axioms RationalInput.scale_edge
#print axioms RationalInput.symmetry
#print axioms RationalInput.scale_tour
#print axioms RationalInput.extrema
#print axioms RationalInput.lift_ratio

#print axioms RationalInput.denominator_size
#print axioms RationalInput.integer_size
