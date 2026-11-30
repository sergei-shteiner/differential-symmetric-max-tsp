import glued_graph
import moment_transfer

namespace GluedTernaryBound
open GraphMomentTransfer GluedParityCertificate

def numerator : Nat := 362447675
def denominator : Nat := 364019712

theorem budget : ternaryBudgetNumerator 84 7 2 129 80 = 2*533232 := by decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth 129 80 wordCount edges.length 7 2 =
      denominator * ternaryExcluded 129 moments.1 2 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*91004928 < 90612209*denominator ∧
    numerator*100 > 99*denominator := by decide

/-- Each assumption names the part of the graph reduction proved in the text.
Rewards are scaled by 129. The source error is in units of 1/32768 pins. -/
theorem no_case (blocks pins error sheets odd changes rails loss reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + error)
    (damage : sheets*pins ≤ odd+changes)
    (expansion : 129*changes ≤ 80*rails)
    (physical : 129*odd + 80*rails ≤ loss)
    (total : reward+loss = 533232*(sheets*blocks)) :
    32768*reward ≤ 17397488400*(sheets*blocks) + sheets*(129*error) := by
  rw [uniform_moments] at source
  change 584944*blocks ≤ 32768*pins + error at source
  have full : 2*(reward+loss) = ternaryBudgetNumerator 84 7 2 129 80*(sheets*blocks) := by
    rw [budget, total]
    omega
  have h := ternary_no 129 80 32768 584944 blocks pins error sheets odd changes
    rails loss reward 84 7 2 source damage expansion physical full
  change 2*((129*584944)*(sheets*blocks)) + 32768*(2*reward) ≤
    32768*(1066464*(sheets*blocks)) + 2*(sheets*(129*error)) at h
  omega

theorem normalized_no_threshold :
    17397488400 * denominator = (32768*533232) * numerator := by decide

/-- A rational target a/d strictly above the ceiling has positive slack. -/
theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    17397488400*d < (32768*533232)*a := by
  change 362447675*d < 364019712*a at above
  omega

end GluedTernaryBound
