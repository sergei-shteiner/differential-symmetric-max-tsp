import parametric_mixed

namespace MarkedBound423
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 579833237
def denominator : Nat := 582414336

theorem budget : blockBudget 423 262 = 5118876 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 423 262) =
      denominator * (423 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 423 262) :
    32768 * x.reward ≤ 166991972256 * (x.sheets*x.blocks) + x.sheets*(423*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 743356512*(x.sheets*x.blocks) ≤
    167735328768*(x.sheets*x.blocks) + x.sheets*(423*x.error) at h
  omega

theorem strict_improvement :
    numerator * 830269440 < 826590001 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    166991972256*d < 167735328768*a := by
  change 579833237*d < 582414336*a at above
  omega

end MarkedBound423
