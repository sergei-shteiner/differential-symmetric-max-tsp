import paired_mixed_504

namespace LiftedTernary504
open CrossParityCertificate CrossPinKernel PairedMixed504

def numerator : Nat := 273162467
def denominator : Nat := 274378752

theorem budget : blockBudget 155 96 = 3751272 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 155 96) =
      denominator * (155 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 155 96) :
    32768 * x.reward ≤ 122376785216 * (x.sheets*x.blocks) + x.sheets*(155*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 544895680*(x.sheets*x.blocks) ≤
    122921680896*(x.sheets*x.blocks) + x.sheets*(155*x.error) at h
  omega

theorem strict_improvement :
    numerator * 426811392 < 424919617 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    122376785216*d < 122921680896*a := by
  change 273162467*d < 274378752*a at above
  omega

end LiftedTernary504
