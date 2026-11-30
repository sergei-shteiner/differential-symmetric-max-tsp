import graph_certificate
import moment_transfer

namespace Binary42Record
open GraphMomentTransfer LabelledParityCertificate

def period : List Nat := [4,4,5,4,4,5,4,4,5,4,4,5,4,5]
def numerator : Nat := 14520871599
def denominator : Nat := 14581760000

theorem parameters :
    period.sum = 61 ∧ 2*period.length = 28 ∧ edges.length = 42 ∧
    binaryBudgetNumerator edges.length 61 28 = 1068*28 ∧
    19999+2*1 = 20001 ∧ 19999+1 = 20000 := by
  rw [graph_valid.2.2.1]
  decide

/-- The fraction is computed from the certified moments of the input file. -/
theorem ceiling :
    (denominator-numerator) * binaryWidth 19999 1 wordCount edges.length 61 28 =
      denominator * binaryExcluded 19999 1 moments.1 moments.2 28 := by
  rw [uniform_moments, graph_valid.2.2.1]
  decide

theorem strict_improvement :
    numerator*2168 < 2159*denominator ∧ numerator*100 > 99*denominator := by decide

end Binary42Record
