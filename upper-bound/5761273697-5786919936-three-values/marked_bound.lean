import parametric_mixed

namespace MarkedBound1868
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 5761273697
def denominator : Nat := 5786919936

theorem budget : blockBudget 1868 1157 = 22605156 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 1868 1157) =
      denominator * (1868 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 1868 1157) :
    32768 * x.reward ≤ 737443033216 * (x.sheets*x.blocks) + x.sheets*(1868*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 3282718592*(x.sheets*x.blocks) ≤
    740725751808*(x.sheets*x.blocks) + x.sheets*(1868*x.error) at h
  omega

theorem strict_improvement :
    numerator * 582414336 < 579833237 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    737443033216*d < 740725751808*a := by
  change 5761273697*d < 5786919936*a at above
  omega

end MarkedBound1868
