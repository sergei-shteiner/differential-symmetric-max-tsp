import graph_certificate
import moment_transfer
import uniform_selector

namespace TernaryCircleRecord
open GraphMomentTransfer LabelledParityCertificate

def period : List Nat := [7]
def numerator : Nat := 6794901749
def denominator : Nat := 6824337408

theorem parameters :
    period.sum * 2 = 2*period.length*7 ∧ edges.length = 42 ∧
    ternaryBudgetNumerator edges.length 7 2 3223 2000 = 13328784 ∧
    2000 < 3223 := by
  rw [graph_valid.2.2.1]
  decide

theorem ceiling :
    (denominator-numerator) * ternaryWidth 3223 2000 wordCount edges.length 7 2 =
      denominator * ternaryExcluded 3223 moments.1 2 := by
  rw [uniform_moments, graph_valid.2.2.1]
  decide

theorem strict_improvement :
    numerator*1628741632 < 1621736621*denominator ∧
    numerator*100 > 99*denominator := by decide

/-- Specialize the NO case to this graph and spacing. All rewards here are
scaled by 3223. `sourceError` measures the error in the block pin sum, in
units of 1/32768. The hypotheses give the source, decoding and budget bounds. -/
theorem no_case (blocks pins sourceError sheets odd changes rails lost reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + sourceError)
    (damage : sheets*pins ≤ odd+changes)
    (expansion : 3223*changes ≤ 2000*rails)
    (physical : 3223*odd + 2000*rails ≤ lost)
    (budget : reward+lost = 6664392*(sheets*blocks)) :
    32768*reward ≤ 217436855968*(sheets*blocks) + sheets*(3223*sourceError) := by
  rw [uniform_moments] at source
  change 292256*blocks ≤ 32768*pins + sourceError at source
  have full : 2*(reward+lost) = ternaryBudgetNumerator 42 7 2 3223 2000*(sheets*blocks) := by
    change 2*(reward+lost) = 13328784*(sheets*blocks)
    omega
  have h := ternary_no 3223 2000 32768 292256 blocks pins sourceError sheets odd
    changes rails lost reward 42 7 2 source damage expansion physical full
  change 2*((3223*292256)*(sheets*blocks)) + 32768*(2*reward) ≤
    32768*(13328784*(sheets*blocks)) + 2*(sheets*(3223*sourceError)) at h
  omega

theorem normalized_no_threshold :
    217436855968 * denominator = (32768*6664392) * numerator := by decide

/-- In units of 1/3223 the two thresholds charge 2000 and 3223 per discrepancy. -/
theorem selector (o : UniformWeightedSelector.Observation)
    (valid : UniformWeightedSelector.feasible o = true) :
    UniformWeightedSelector.score 2000 3223 o +
      2000*UniformWeightedSelector.rails o + 3223*UniformWeightedSelector.signals o ≤
        UniformWeightedSelector.budget 2000 3223 o.contact :=
  UniformWeightedSelector.local_account _ _ (by decide) _ valid

end TernaryCircleRecord
