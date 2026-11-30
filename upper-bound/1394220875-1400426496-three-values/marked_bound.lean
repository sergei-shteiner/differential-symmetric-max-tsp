import parametric_mixed

namespace MarkedBound113
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 1394220875
def denominator : Nat := 1400426496

theorem budget : blockBudget 113 70 = 1367604 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 113 70) =
      denominator * (113 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 113 70) :
    32768 * x.reward ≤ 44615068000 * (x.sheets*x.blocks) + x.sheets*(113*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 198579872*(x.sheets*x.blocks) ≤
    44813647872*(x.sheets*x.blocks) + x.sheets*(113*x.error) at h
  omega

theorem strict_improvement :
    numerator * 136335360 < 135731273 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    44615068000*d < 44813647872*a := by
  change 1394220875*d < 1400426496*a at above
  omega

end MarkedBound113
