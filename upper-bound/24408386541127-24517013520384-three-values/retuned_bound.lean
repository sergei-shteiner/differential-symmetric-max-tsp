import parametric_mixed

namespace RetunedCircleBound
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 24408386541127
def denominator : Nat := 24517013520384

theorem budget : blockBudget 1978021 1225513 = 23942396016 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 1978021 1225513) =
      denominator * (1978021 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 1978021 1225513) :
    32768 * x.reward ≤ 781068369316064 * (x.sheets*x.blocks) +
      x.sheets*(1978021*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 3476063336224*(x.sheets*x.blocks) ≤
    784544432652288*(x.sheets*x.blocks) + x.sheets*(1978021*x.error) at h
  omega

theorem strict_improvement :
    numerator * 285078528 < 283815437 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    781068369316064*d < (32768*23942396016)*a := by
  change 24408386541127*d < 24517013520384*a at above
  omega

end RetunedCircleBound
