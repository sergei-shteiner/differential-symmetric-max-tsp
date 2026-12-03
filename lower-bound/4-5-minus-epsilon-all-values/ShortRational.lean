import ShortLaw
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact conversion of a finite rational distribution to a finite multiset
and use of that distribution with the tour theorem. -/
namespace CappedShortRational
open CheapForest PathSplice CappedShortTour CappedShortLaw
open scoped BigOperators

private theorem repeated {A : Type*} (xs : List A) (d : ℕ) (g : A → ℕ) :
    (((xs.flatMap (fun x => List.replicate d x)).map g).sum) = d * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, List.sum_replicate, nsmul_eq_mul, Nat.mul_add]

/-- Every finite nonnegative rational measure has a common positive integer
denominator and one actual list representing all its observable integrals. -/
theorem finite_rational_law {A : Type*} [Fintype A] (mass : A → ℚ)
    (nn : ∀ x, 0 ≤ mass x) :
    ∃ (d : ℕ) (xs : List A), 0 < d ∧ ∀ g : A → ℕ,
      (((xs.map g).sum : ℕ) : ℚ) = d * ∑ i, mass i * (g i : ℚ) := by
  classical
  suffices h : ∀ s : Finset A, ∃ (d : ℕ) (xs : List A), 0 < d ∧ ∀ g : A → ℕ,
      (((xs.map g).sum : ℕ) : ℚ) = d * ∑ i ∈ s, mass i * (g i : ℚ) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,[],by decide,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨d,xs,hd,mom⟩ := ih
    let r := mass a
    refine ⟨d*r.den, List.replicate (d*r.num.toNat) a ++ xs.flatMap (fun x => List.replicate r.den x),
      Nat.mul_pos hd r.den_pos,?_⟩
    intro g
    simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,nsmul_eq_mul,repeated,
      Nat.cast_add,Nat.cast_mul,mom,Finset.sum_insert fresh]
    have hn : ((r.num.toNat:ℕ):ℚ) = (r.num:ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (nn a))
    push_cast
    rw [hn, ← r.mul_den_eq_num]
    change _ = _ * (r * _ + _)
    ring

private theorem ones {A : Type*} (xs : List A) : (xs.map (fun _ => 1 : A → ℕ)).sum = xs.length := by
  induction xs <;> simp_all [Nat.add_comm]

/-- The matching sample type and its law may be any finite type and any
rational probabilities, including zero atoms. -/
theorem short_tour_of_rational_law {A : Type*} [Fintype A] {n L : ℕ}
    (edges : List (WeightedEdge n)) (draw : A → Draw n L (price edges))
    (mass : A → ℚ) (nn : ∀ x, 0 ≤ mass x) (total : ∑ x, mass x = 1)
    (hL : 0 < L) (large : 2*L ≤ n)
    (boundaries : ∀ i < n, ∀ j < n, i ≠ j →
      (L:ℚ)^2*(∑ x, mass x * (boundary L ((draw x).layer i) * boundary L ((draw x).layer j) : ℕ)) ≤ 4)
    (deficit : ∀ i < n, (L:ℚ)^2*(∑ x, mass x * (missing (draw x) i : ℕ)) ≤ 2)
    (H : ℕ) (maximum : ∀ t : List ℕ, t.Perm (List.range n) → cycleCost (price edges) t ≤ (H:ℤ)) :
    ∃ t : List ℕ, t.Perm (List.range n) ∧ (L:ℤ)*cycleCost (price edges) t ≤ 6*(H:ℤ) := by
  classical
  obtain ⟨d,xs,hd,mom⟩ := finite_rational_law mass nn
  have lengthQ := mom (fun _ => 1)
  simp only [ones,Nat.cast_one,mul_one,total] at lengthQ
  have lengthN : xs.length = d := by exact_mod_cast lengthQ
  have live : xs.map draw ≠ [] := by simp; intro h; simp [h] at lengthN; omega
  apply short_tour_of_matchings edges (xs.map draw) live hL large _ _ H maximum
  · intro i hi j hj ne
    let g (x : A) := boundary L ((draw x).layer i) * boundary L ((draw x).layer j)
    change L^2*((xs.map draw).map (fun s => boundary L (s.layer i)*boundary L (s.layer j))).sum ≤ _
    rw [List.map_map,List.length_map,lengthN]
    change L^2*(xs.map g).sum ≤ 4*d
    have h := boundaries i hi j hj ne
    change (L:ℚ)^2 * (∑ x, mass x * (g x : ℚ)) ≤ 4 at h
    have k : (L:ℚ)^2 * ((xs.map g).sum : ℚ) ≤ 4 * (d:ℚ) := by
      rw [mom, mul_left_comm]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0:ℚ) ≤ d)
    exact_mod_cast k
  · intro i hi
    let g (x : A) := missing (draw x) i
    rw [List.map_map,List.length_map,lengthN]
    change L^2*(xs.map g).sum ≤ 2*d
    have h := deficit i hi
    change (L:ℚ)^2 * (∑ x, mass x * (g x : ℚ)) ≤ 2 at h
    have k : (L:ℚ)^2 * ((xs.map g).sum : ℚ) ≤ 2*(d:ℚ) := by
      rw [mom, mul_left_comm]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d : (0:ℚ) ≤ d)
    exact_mod_cast k

end CappedShortRational
#print axioms CappedShortRational.finite_rational_law
#print axioms CappedShortRational.short_tour_of_rational_law
