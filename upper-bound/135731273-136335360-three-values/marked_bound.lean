import parametric_mixed

namespace MarkedCircleBound
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 135731273
def denominator : Nat := 136335360

theorem budget : blockBudget 297 184 = 3594780 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 297 184) =
      denominator * (297 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 297 184) :
    32768 * x.reward ≤ 117271819872 * (x.sheets*x.blocks) + x.sheets*(297*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 521931168*(x.sheets*x.blocks) ≤
    117793751040*(x.sheets*x.blocks) + x.sheets*(297*x.error) at h
  omega

theorem strict_improvement :
    numerator * 24517013520384 < 24408386541127 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    117271819872*d < (32768*3594780)*a := by
  change 135731273*d < 136335360*a at above
  omega

end MarkedCircleBound
