import graph_certificate
import moment_transfer
import binary_arithmetic
import uniform_selector

namespace Ternary42Record
open GraphMomentTransfer LabelledParityCertificate

def period : List Nat := [6,7,7]
def numerator : Nat := 1621736621
def denominator : Nat := 1628741632

theorem parameters :
    period.sum * 3 = 2*period.length*10 ∧ edges.length = 42 ∧
    ternaryBudgetNumerator edges.length 10 3 767 500 = 3*1590568 ∧
    500 < 767 := by
  rw [graph_valid.2.2.1]
  decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth 767 500 wordCount edges.length 10 3 =
      denominator * ternaryExcluded 767 moments.1 3 := by
  rw [uniform_moments, graph_valid.2.2.1]
  decide

theorem strict_improvement :
    numerator*37779778560 < 37622936419*denominator ∧
    numerator*Binary42Record.denominator < Binary42Record.numerator*denominator ∧
    numerator*100 > 99*denominator := by decide

/-- In units of 1/767 the two thresholds charge 500 and 767 per discrepancy. -/
theorem selector (o : UniformWeightedSelector.Observation)
    (valid : UniformWeightedSelector.feasible o = true) :
    UniformWeightedSelector.score 500 767 o +
      500*UniformWeightedSelector.rails o + 767*UniformWeightedSelector.signals o ≤
        UniformWeightedSelector.budget 500 767 o.contact :=
  UniformWeightedSelector.local_account _ _ (by decide) _ valid

end Ternary42Record
