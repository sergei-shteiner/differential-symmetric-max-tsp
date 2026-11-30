import graph_certificate
import moment_transfer
import uniform_selector

namespace PeriodSevenTernaryRecord
open GraphMomentTransfer LabelledParityCertificate

def expansionNum : Nat := 129
def expansionDen : Nat := 80
def periodLength : Nat := 7
def blockContacts : Nat := 42
def numerator : Nat := 90612209
def denominator : Nat := 91004928

/-- Density is seven checkers per two contacts. All rewards in the NO inequality
are multiplied by 129. The normalized unscaled per-block budget is 88872/43. -/
theorem parameters :
    edges.length = blockContacts ∧ expansionDen < expansionNum ∧
    ternaryBudgetNumerator blockContacts periodLength 2 expansionNum expansionDen = 2*266616 ∧
    43*266616 = expansionNum*88872 := by
  rw [graph_valid.2.2.1]
  decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth expansionNum expansionDen wordCount edges.length periodLength 2 =
      denominator * ternaryExcluded expansionNum moments.1 2 := by
  rw [uniform_moments, graph_valid.2.2.1]
  decide

theorem strict_improvement :
    numerator*6824337408 < 6794901749*denominator ∧
    numerator*100 > 99*denominator := by decide

/-- Scaled NO reward for any blocks and sheets, including source error in
1/32768 pin units. Expansion and the all-tour decoder enter as hypotheses. -/
theorem no_case (blocks pins sourceError sheets odd changes rails lost reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + sourceError)
    (damage : sheets*pins ≤ odd+changes)
    (expansion : 129*changes ≤ 80*rails)
    (physical : 129*odd + 80*rails ≤ lost)
    (budget : reward+lost = 266616*(sheets*blocks)) :
    32768*reward ≤ 8698772064*(sheets*blocks) + sheets*(129*sourceError) := by
  rw [uniform_moments] at source
  change 292256*blocks ≤ 32768*pins + sourceError at source
  have full : 2*(reward+lost) = ternaryBudgetNumerator 42 7 2 129 80*(sheets*blocks) := by
    change 2*(reward+lost) = 533232*(sheets*blocks)
    omega
  have h := ternary_no 129 80 32768 292256 blocks pins sourceError sheets odd
    changes rails lost reward 42 7 2 source damage expansion physical full
  change 2*((129*292256)*(sheets*blocks)) + 32768*(2*reward) ≤
    32768*(533232*(sheets*blocks)) + 2*(sheets*(129*sourceError)) at h
  omega

theorem normalized_no_threshold :
    8698772064 * denominator = (32768*266616) * numerator := by decide

theorem selector (o : UniformWeightedSelector.Observation)
    (valid : UniformWeightedSelector.feasible o = true) :
    UniformWeightedSelector.score expansionDen expansionNum o +
      expansionDen*UniformWeightedSelector.rails o + expansionNum*UniformWeightedSelector.signals o ≤
        UniformWeightedSelector.budget expansionDen expansionNum o.contact :=
  UniformWeightedSelector.local_account _ _ (by decide) _ valid


/-- Write the density as s/D and the expansion as L/D. The single contact
cut gives L ≤ 2D; the block cut in the written proof gives L ≤ s. -/
theorem limiting_budget_floor (s D L : Nat) (single : L ≤ 2*D) (blocks : L ≤ s) :
    30*L ≤ 12*L + 4*D + 16*s := by omega

theorem fixed_graph_method_floor :
    (1290240-1281107)*(43008*30) = 9133*1290240 ∧
    1281107*100 > 99*1290240 := by decide

theorem cubic_method_floor :
    (120-119)*(4*30) = 120 ∧ 119*100 > 99*120 := by decide

end PeriodSevenTernaryRecord
