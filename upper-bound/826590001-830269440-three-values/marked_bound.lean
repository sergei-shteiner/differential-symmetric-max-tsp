import parametric_mixed

namespace MarkedBound134
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 826590001
def denominator : Nat := 830269440

theorem budget : blockBudget 134 83 = 1621620 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 134 83) =
      denominator * (134 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 134 83) :
    32768 * x.reward ≤ 52901760064 * (x.sheets*x.blocks) + x.sheets*(134*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 235484096*(x.sheets*x.blocks) ≤
    53137244160*(x.sheets*x.blocks) + x.sheets*(134*x.error) at h
  omega

theorem strict_improvement :
    numerator * 359374848 < 357782255 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    52901760064*d < 53137244160*a := by
  change 826590001*d < 830269440*a at above
  omega

end MarkedBound134
