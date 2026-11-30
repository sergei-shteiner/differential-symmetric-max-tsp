import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GapBudget

/-- Two independent assignments satisfy the product of their numbers of
satisfied source constraints in the complete family of ordered pairs. -/
theorem satisfied_pairs {I : Type*} (eqs : Finset I) (left right : I → Prop)
    [DecidablePred left] [DecidablePred right] :
    (((eqs ×ˢ eqs).filter fun ij => left ij.1 ∧ right ij.2).card) =
      (eqs.filter left).card * (eqs.filter right).card := by
  rw [Finset.filter_product left right, Finset.card_product]

/-- The full Cartesian product converts the YES and NO source bounds to a
gap of at least 3/4-3ε on the normalized objective. -/
theorem pair_gap (yes no eps : ℚ) (hy : 1-eps ≤ yes) (hn : no ≤ 1/2+eps)
    (hne : 0 ≤ no) (he' : eps ≤ 1) :
    3/4-3*eps ≤ yes^2-no^2 := by
  have a := mul_self_le_mul_self (show 0 ≤ 1-eps by linarith) hy
  have b := mul_self_le_mul_self hne hn
  nlinarith

theorem budget_for_one_percent (budget gap : ℚ) (positive : 0 < budget) :
    1-gap/budget < 99/100 ↔ budget < 100*gap := by
  constructor
  · intro h
    have e : (1:ℚ)/100 < gap/budget := by linarith
    have := (lt_div_iff₀ positive).mp e
    linarith
  · intro h
    have e : (1:ℚ)/100 < gap/budget := (lt_div_iff₀ positive).mpr (by linarith)
    linarith

theorem wheel73_margin (ratio : ℚ) :
    467/468 < ratio ↔ (1-ratio)*234 < 1/2 := by constructor <;> intro <;> linarith

theorem uniform_wheel_margin (ratio : ℚ) :
    461/462 < ratio ↔ (1-ratio)*231 < 1/2 := by constructor <;> intro <;> linarith

/-- Finite comparison of the YES output and the NO upper bound, after
charging the finite-size and regular-XOR errors. -/
theorem separates (N E err ratio A M m : ℚ) (hr : 0 ≤ ratio) (hu : ratio ≤ 1)
    (hmin : 0 ≤ m) (hmax : N-err ≤ M)
    (solution : ratio*M+(1-ratio)*m ≤ A)
    (margin : (1-ratio)*N+(1+ratio)*err < E/2) :
    N-E/2+err < A := by
  have hy := mul_le_mul_of_nonneg_left hmax hr
  have positive := mul_nonneg (show 0 ≤ 1-ratio by linarith) hmin
  nlinarith

end GapBudget
