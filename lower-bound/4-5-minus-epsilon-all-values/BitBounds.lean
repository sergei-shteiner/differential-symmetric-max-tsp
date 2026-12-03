import Solver
import RationalInput

/-! Binary magnitude bounds along the actual rational-to-ordinary reduction.
Uniform averaging, matchings and extremal tours in the correctness proof do
not occur in the computation of the centered price matrix. -/
namespace TransferBitBounds
open CenterDistances CenterOptimal CenterAlgorithm FourFifthsSolver TourAlgorithm RationalInput
open Finset
open scoped BigOperators

/-- Total magnitude bits of numerators and denominators in the full matrix.
Sign bits and other encoding overhead can only increase the input size. -/
abbrev inputBits {n : ℕ} (w : Instance n) := numeratorBits w + denominatorBits w

/-- Each of k Bellman relaxations can decrease a distance by at most B.
The option to stop at the current vertex bounds every distance above by zero. -/
theorem distance_bounds {V : Type} (vs : List V) (arc : V → V → Bool)
    (w : V → V → ℤ) (B : ℕ) (bounded : ∀ i j, -(B:ℤ) ≤ w i j) (k : ℕ) (i : V) :
    -((k:ℤ)*B) ≤ distances vs arc w k i ∧ distances vs arc w k i ≤ 0 := by
  induction k generalizing i with
  | zero => simp [distances]
  | succ k ih =>
    let prev := distances vs arc w k
    have low (j : V) : -(((k:ℤ)+1)*B) ≤ w i j + prev j := by
      have h := (ih j).1
      dsimp only [prev]
      nlinarith only [h,bounded i j]
    change _ ≤ relax vs arc w prev i ∧ relax vs arc w prev i ≤ 0
    have fold (us : List V) :
        -(((k:ℤ)+1)*B) ≤ relax us arc w prev i ∧ relax us arc w prev i ≤ 0 := by
      induction us with
      | nil => simp [relax]
      | cons j us small =>
        change _ ≤ (if arc i j then min (w i j + prev j) (relax us arc w prev i) else _)
          ∧ (if arc i j then min (w i j + prev j) (relax us arc w prev i) else _) ≤ _
        split
        · exact ⟨le_min (low j) small.1,(min_le_right ..).trans small.2⟩
        · exact small
    simpa using fold vs

/-- The potentials returned by the centered solver have magnitude at most
2nB. This bound applies without any hypothesis on the computed factor. -/
theorem potential_bounds (n d : ℕ) (w : Weights) (B : ℕ)
    (bounded : ∀ i j : Fin n, (w i j).natAbs ≤ B) (i : Fin n) :
    ((cappedCenter n d w).potential i).natAbs ≤ 2*n*B := by
  let vs := vertices n
  let W := fun (i j : Fin n) => w i j
  let ns : List (Node (Fin n)) := vs.map Sum.inl ++ vs.map Sum.inr
  let y := optimalFactor n d vs vertex_mem W
  let D := distances ns (arc y) (edgePrice W) ns.length
  have steps : ns.length = 2*n := by
    have e := congrArg List.length (vertex_values n)
    simp only [List.length_map,List.length_range] at e
    simp [ns,vs,e,two_mul]
  have low (a b : Node (Fin n)) : -(B:ℤ) ≤ edgePrice W a b := by
    cases a with
    | inl i =>
      cases b with
      | inl => simp [edgePrice]
      | inr j =>
        have abs := (abs_le.mp (by simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr (bounded i j)) :
            |w i.val j.val| ≤ (B:ℤ))).1
        exact abs
    | inr j =>
      cases b with
      | inr => simp [edgePrice]
      | inl i =>
        have abs := (abs_le.mp (by simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr (bounded i j)) :
            |w i.val j.val| ≤ (B:ℤ))).2
        exact neg_le_neg abs
  have left := distance_bounds ns (arc y) (edgePrice W) B low ns.length (.inl i)
  have right := distance_bounds ns (arc y) (edgePrice W) B low ns.length (.inr i)
  change -((ns.length:ℤ)*B) ≤ D (.inl i) ∧ D (.inl i) ≤ 0 at left
  change -((ns.length:ℤ)*B) ≤ D (.inr i) ∧ D (.inr i) ≤ 0 at right
  have p := price_as_distance n d vs vertex_mem W i
  change (cappedCenter n d w).potential i = D (.inl i) - D (.inr i) at p
  have r : |(cappedCenter n d w).potential i| ≤ ((2*n*B:ℕ):ℤ) := by
    rw [steps] at left right
    rw [p,abs_le]; push_cast at *; constructor <;> omega
  simpa only [← Int.natCast_natAbs,Int.ofNat_le] using r

/-- Both the signed repair prices and the nonnegative prices submitted to
the ordinary oracle have magnitude at most (4n+2)B. -/
theorem residual_bounds (n d : ℕ) (w : Weights) (B : ℕ)
    (bounded : ∀ i j : Fin n, (w i j).natAbs ≤ B) (i j : Fin n) :
    let s := residual w (cappedCenter n d w)
    (s i j).natAbs ≤ (4*n+2)*B ∧ (clip s i j).natAbs ≤ (4*n+2)*B := by
  let c := cappedCenter n d w
  have c1 := potential_bounds n d w B bounded i
  have c2 := potential_bounds n d w B bounded j
  have cw := bounded i j
  have get {i : Fin n} : extend c.potential i.val = c.potential i := by simp [extend,i.isLt]
  let s := residual w c
  have price : s i j = 2*w i j - c.potential i - c.potential j := by
    simp only [s,residual,DifferentialTSP.shifted,double,get]
  have hi : |c.potential i| ≤ ((2*n*B:ℕ):ℤ) := by simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr c1)
  have hj : |c.potential j| ≤ ((2*n*B:ℕ):ℤ) := by simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr c2)
  have hw : |w i j| ≤ (B:ℤ) := by simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr cw)
  have bound : |s i j| ≤ (((4*n+2)*B:ℕ):ℤ) := by
    rw [abs_le,price]; rw [abs_le] at hi hj hw; push_cast at *
    constructor <;> nlinarith
  have clipped : |clip s i j| ≤ (((4*n+2)*B:ℕ):ℤ) := by
    unfold clip
    rw [abs_of_nonneg (le_max_left ..),max_le_iff]
    exact ⟨by positivity, (le_abs_self _).trans bound⟩
  constructor
  · exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using bound)
  · exact Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using clipped)

/-- The arithmetic in scoring a Hamiltonian candidate uses at most the sum
of n edge magnitudes. This also covers the repair routine's clipped scores. -/
theorem tour_magnitude (n : ℕ) (w : Weights) (C : ℕ)
    (bound : ∀ i j : ℕ, i < n → j < n → (w i j).natAbs ≤ C)
    (t : List ℕ) (perm : t.Perm (List.range n)) :
    (PathSplice.cycleCost w t).natAbs ≤ n*C := by
  have step (tail : List ℕ) (z : ℕ) (hz : z < n) (cities : ∀ i ∈ tail, i < n)
      (a : ℕ) (ha : a < n) :
      (PathSplice.walk w a tail z).natAbs ≤ (tail.length+1)*C := by
    induction tail generalizing a with
    | nil => simpa [PathSplice.walk] using bound a z ha hz
    | cons b tail ih =>
      have hb := cities b (by simp)
      have next := ih (fun i hi => cities i (by simp [hi])) b hb
      have both := Nat.le_trans (Int.natAbs_add_le (w a b) (PathSplice.walk w b tail z))
        (Nat.add_le_add (bound a b ha hb) next)
      change _ ≤ (tail.length + 1 + 1)*C
      rw [Nat.succ_mul]; exact both.trans (Nat.le_of_eq (Nat.add_comm ..))
  have in_range (i) (hi : i ∈ t) := List.mem_range.mp (perm.mem_iff.mp hi)
  have size : t.length = n := by simpa using perm.length_eq
  cases t with
  | nil => simp [PathSplice.cycleCost]
  | cons a tail =>
    have ha := in_range a (by simp)
    rw [← size]
    exact step tail a ha (fun i hi => in_range i (by simp [hi])) a ha

/-- A bound on the actual binary magnitude needed for each nonnegative
ordinary-oracle input, in terms of just the finite rational input matrix. -/
theorem oracle_digits {n : ℕ} (w : Instance n) (d : ℕ) (i j : Fin n) :
    let z := integerEdge w (denominator w)
    let h := clip (residual z (cappedCenter n d z))
    digits (h i j).natAbs ≤ inputBits w + digits (4*n+2) := by
  let z := integerEdge w (denominator w)
  let h := clip (residual z (cappedCenter n d z))
  have hw (i j : Fin n) : (z i j).natAbs ≤ 2^(inputBits w) := by
    simpa only [z,inputBits,Nat.add_comm] using (integer_size w i j).le
  have b : (h i j).natAbs ≤ (4*n+2)*2^(inputBits w) := (residual_bounds n d z _ hw i j).2
  have strict : (h i j).natAbs < 2^(inputBits w + digits (4*n+2)) := by
    rw [pow_add,mul_comm]
    exact lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity))
  change (h i j).natAbs.log2 + 1 ≤ _
  by_cases zero : (h i j).natAbs = 0
  · simp [zero,digits]; omega
  · exact Nat.succ_le_of_lt ((Nat.log2_lt zero).mpr strict)

end TransferBitBounds
#print axioms TransferBitBounds.distance_bounds
#print axioms TransferBitBounds.potential_bounds
#print axioms TransferBitBounds.residual_bounds
#print axioms TransferBitBounds.tour_magnitude
#print axioms TransferBitBounds.oracle_digits
