import parametric_mixed

namespace SwitchedTernaryBound
open CrossParityCertificate CrossPinKernel ParametricMixed

def numerator : Nat := 424919617
def denominator : Nat := 426811392

theorem budget : blockBudget 155 96 = 1875636 := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * blockBudget 155 96) =
      denominator * (155 * pinMass) := by
  rw [pin_moment]
  decide

theorem no_case (x : ObservationData 155 96) :
    32768 * x.reward ≤ 61188424848 * (x.sheets*x.blocks) + x.sheets*(155*x.error) := by
  have h := tour_no_bound x
  rw [pin_moment, budget] at h
  change 32768*x.reward + 272415600*(x.sheets*x.blocks) ≤
    61460840448*(x.sheets*x.blocks) + x.sheets*(155*x.error) at h
  omega

theorem strict_improvement :
    numerator * 1920651264 < 1912139129 * denominator ∧
      99 * denominator < 100 * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    61188424848*d < 61460840448*a := by
  change 424919617*d < 426811392*a at above
  omega

end SwitchedTernaryBound
