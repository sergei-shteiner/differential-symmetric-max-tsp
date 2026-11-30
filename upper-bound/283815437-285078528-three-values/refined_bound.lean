import parametric_mixed

namespace RefinedCircleBound
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 283815437
def denominator : Nat := 285078528

theorem budget : blockBudget 92 57 = 1113588 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 92 57) =
      denominator * (92 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 92 57) :
    32768 * x.reward ≤ 36328375936 * (x.sheets*x.blocks) + x.sheets*(92*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 161675648*(x.sheets*x.blocks) ≤
    36490051584*(x.sheets*x.blocks) + x.sheets*(92*x.error) at h
  omega

theorem strict_improvement :
    numerator * 1053609984 < 1048942039 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    36328375936*d < (32768*1113588)*a := by
  change 283815437*d < 285078528*a at above
  omega

end RefinedCircleBound
