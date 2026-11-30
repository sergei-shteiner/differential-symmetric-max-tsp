import parametric_mixed

namespace MarkedBound247
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 3047400877
def denominator : Nat := 3060965376

/-- The two circles contribute ordinary and raw crossings at a matched zero.
    A checker has at most one marked gap on the second circle. -/
theorem zero_pair_restrictions (ordinary₁ raw₁ ordinary₂ raw₂ : Nat)
    (rawCount : ordinary₁ ≤ raw₁) (markedGap : raw₂ ≤ ordinary₂ + 1)
    (maximizing : ¬ (2 ≤ ordinary₁ + ordinary₂ ∧ 3 ≤ raw₁ + raw₂)) :
    (raw₂ = 2 → ordinary₁ = 0) ∧
    (ordinary₂ = 1 → raw₂ = 1 → raw₁ = 2 → ordinary₁ = 0) ∧
    (1 ≤ raw₂ → ordinary₁ < 2) := by omega

theorem budget : blockBudget 247 153 = 2989224 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 247 153) =
      denominator * (247 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 247 153) :
    32768 * x.reward ≤ 97516828064 * (x.sheets*x.blocks) + x.sheets*(247*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 434063968*(x.sheets*x.blocks) ≤
    97950892032*(x.sheets*x.blocks) + x.sheets*(247*x.error) at h
  omega

theorem strict_improvement :
    numerator * 1400426496 < 1394220875 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    97516828064*d < 97950892032*a := by
  change 3047400877*d < 3060965376*a at above
  omega

end MarkedBound247
