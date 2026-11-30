import parametric_mixed

namespace CoupledCircleBound
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 1048942039
def denominator : Nat := 1053609984

theorem budget : blockBudget 255 158 = 3086748 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 255 158) =
      denominator * (255 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 255 158) :
    32768 * x.reward ≤ 100698435744 * (x.sheets*x.blocks) + x.sheets*(255*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 448122720*(x.sheets*x.blocks) ≤
    101146558464*(x.sheets*x.blocks) + x.sheets*(255*x.error) at h
  omega

theorem strict_improvement :
    numerator * 2020515840 < 2011564369 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    100698435744*d < (32768*3086748)*a := by
  change 1048942039*d < 1053609984*a at above
  omega

end CoupledCircleBound
