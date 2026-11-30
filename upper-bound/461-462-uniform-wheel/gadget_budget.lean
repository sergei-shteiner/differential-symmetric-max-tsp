import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GadgetBudget
open Finset
open scoped BigOperators

/-- Exact dual aggregation for a fixed pair of canonical paths. The
coefficients a,b select the two paths and F selects the internal forests. -/
theorem certificate {Edge Row : Type*} [Fintype Edge] [Fintype Row]
    (a b w : Edge → ℝ) (F : Row → Edge → ℝ) (d y : Row → ℝ) (K z₁ z₂ : ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : 0 ≤ K) (hy : ∀ i, 0 ≤ y i)
    (p : ∑ e, a e * w e = K) (q : ∑ e, b e * w e = K)
    (cap : ∀ i, (∑ e, F i e * w e) + d i ≤ K)
    (edge : ∀ e, z₁ * a e + z₂ * b e ≤ ∑ i, y i * F i e)
    (one : (∑ i, y i) - z₁ - z₂ ≤ 1) : ∑ i, y i * d i ≤ K := by
  have upper := sum_le_sum (s := (univ : Finset Row))
    (fun i _ => mul_le_mul_of_nonneg_left (cap i) (hy i))
  simp_rw [mul_add, mul_sum] at upper
  rw [sum_add_distrib, ←sum_mul] at upper
  have lower := sum_le_sum (s := (univ : Finset Edge))
    (fun e _ => mul_le_mul_of_nonneg_right (edge e) (hw e))
  simp_rw [add_mul, sum_mul, mul_assoc] at lower
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, p, q, sum_comm] at lower
  have last := mul_le_mul_of_nonneg_right one hk
  linarith

/-- Closing the canonical endpoints outside and removing any one path edge
gives a compatible forest. The numerical part then applies to any order. -/
theorem path_budget {Edge : Type*} [Fintype Edge] (w : Edge → ℝ) (K : ℝ)
    (path : ∑ e, w e = K) (delete : ∀ e, K - w e ≤ K - 1) :
    (Fintype.card Edge : ℝ) ≤ K := by
  have h := sum_le_sum (s := (univ : Finset Edge))
    (fun e _ => (show (1:ℝ) ≤ w e by linarith [delete e]))
  simpa [path] using h

end GadgetBudget
