import paired_mixed_1008

namespace LiftedTernary1008
open CrossParityCertificate CrossPinKernel PairedMixed1008

def numerator : Nat := 7648544581
def denominator : Nat := 7682605056

theorem budget : blockBudget 155 96 = 7502544 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 155 96) =
      denominator * (155 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 155 96) :
    32768 * x.reward ≤ 244753426592 * (x.sheets*x.blocks) + x.sheets*(155*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 1089935200*(x.sheets*x.blocks) ≤
    245843361792*(x.sheets*x.blocks) + x.sheets*(155*x.error) at h
  omega

theorem strict_improvement :
    numerator * 274378752 < 273162467 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    244753426592*d < 245843361792*a := by
  change 7648544581*d < 7682605056*a at above
  omega

end LiftedTernary1008
