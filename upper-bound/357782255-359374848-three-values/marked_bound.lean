import parametric_mixed

namespace MarkedBound783
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 357782255
def denominator : Nat := 359374848

theorem budget : blockBudget 783 485 = 9475704 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 783 485) =
      denominator * (783 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 783 485) :
    32768 * x.reward ≤ 309123868320 * (x.sheets*x.blocks) + x.sheets*(783*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 1376000352*(x.sheets*x.blocks) ≤
    310499868672*(x.sheets*x.blocks) + x.sheets*(783*x.error) at h
  omega

theorem strict_improvement :
    numerator * 3060965376 < 3047400877 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    309123868320*d < 310499868672*a := by
  change 357782255*d < 359374848*a at above
  omega

end MarkedBound783
