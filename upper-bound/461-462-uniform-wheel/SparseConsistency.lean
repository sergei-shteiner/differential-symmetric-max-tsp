import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SparseConsistency

/-- Average over all independent fair signs on the list of block weights. -/
def avg (weights : List ℚ) (f : ℚ → ℚ) (offset : ℚ) : ℚ :=
  match weights with
  | [] => f offset
  | a :: rest => (avg rest f (offset+a) + avg rest f (offset-a))/2

theorem second_moment (weights : List ℚ) (offset : ℚ) :
    avg weights (fun x => x^2) offset = offset^2 + (weights.map (fun x => x^2)).sum := by
  induction weights generalizing offset with
  | nil => simp [avg]
  | cons a rest ih => simp only [avg, ih, List.map_cons, List.sum_cons]; ring

theorem avg_square (weights : List ℚ) (f : ℚ → ℚ) (offset : ℚ) :
    (avg weights f offset)^2 ≤ avg weights (fun x => (f x)^2) offset := by
  induction weights generalizing offset with
  | nil => rfl
  | cons a rest ih =>
    simp only [avg]
    have h₁ := ih (offset+a)
    have h₂ := ih (offset-a)
    nlinarith [sq_nonneg (avg rest f (offset+a) - avg rest f (offset-a))]

theorem discrepancy (weights : List ℚ) :
    (avg weights abs 0)^2 ≤ (weights.map (fun x => x^2)).sum := by
  have bound := avg_square weights abs 0
  simpa only [sq_abs, second_moment, zero_pow (by decide : 2 ≠ 0), zero_add] using bound

theorem capped_discrepancy (weights : List ℚ) (cap : ℚ)
    (bounds : ∀ w ∈ weights, 0 ≤ w ∧ w ≤ cap) :
    (avg weights abs 0)^2 ≤ cap*weights.sum := by
  apply (discrepancy weights).trans
  induction weights with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨lo, hi⟩ := bounds a (by simp)
    have tail := ih (fun w hw => bounds w (by simp [hw]))
    have step := mul_le_mul_of_nonneg_right hi lo
    simp only [List.map_cons, List.sum_cons]
    nlinarith

/-- The tree leaves B interblock edges and the graph contains R extra edges.
Here err is an upper bound on the mean absolute contact imbalance. -/
theorem surplus (d c B R err lam : ℚ)
    (crossings : lam*(d-err)/2 ≤ (B+R)/2) (degrees : R ≤ c/2+1) :
    lam*(d-err)-B ≤ R ∧ 2*(lam*(d-err)-B-1) ≤ c := by
  constructor <;> linarith

end SparseConsistency
