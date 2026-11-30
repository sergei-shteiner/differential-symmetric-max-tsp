import wiring_budget
import merged_kernel

namespace MergedMixedBound
open MergedParityCertificate MergedPinKernel MixedWiringBudget

def numerator : Nat := 1005782429
def denominator : Nat := 1010257920

theorem budget : 2 * 986580 = 126 * (2 * (9 * 163 + 7 * 101) + 7 * (16 * 101)) := by decide

theorem ceiling :
    (denominator - numerator) * (wordCount * 986580) =
      denominator * (163 * pinMass) := by
  rw [pin_moment]
  decide

theorem strict_improvement :
    numerator * 11225088 < 11175373 * denominator ∧ 99 * denominator < 100 * numerator := by decide

/-- Source and wiring are measured on the same replicated 126-contact blocks.
The physical charge is derived from the two actual device lists. -/
theorem tour_no_bound (cs : List Device) (qs : List UniformWeightedSelector.Observation)
    (hs : List Hub) (rs : List Rail) (blocks sheets pins error changes reward : Nat)
    (contacts : ∀ x ∈ cs, MixedContact.feasible x.1 x.2 = true)
    (checkers : ∀ x ∈ qs, UniformWeightedSelector.feasible x = true)
    (onlyCheckers : ∀ x ∈ qs, x.contact = false)
    (signalInventory : (hs.map hubErrors).sum = (cs.map signalErrors).sum)
    (railInventory : (rs.map wireErrors).sum =
      (cs.map railErrors).sum + (qs.map UniformWeightedSelector.rails).sum)
    (weight : reward = (cs.map (observed 163 101)).sum +
      (qs.map (UniformWeightedSelector.score 101 163)).sum)
    (cityCount : cs.length*(163*9+101*7)+qs.length*(101*16) = 986580*(sheets*blocks))
    (source : pinMass*blocks ≤ wordCount*pins + error)
    (damage : sheets*pins ≤ (hs.map oddHub).sum + changes)
    (expansion : 163*changes ≤ 101*(rs.map disagreement).sum) :
    32768*reward ≤ 32185037728*(sheets*blocks)+sheets*(163*error) := by
  have charge := physical_budget 163 101 (by decide) cs qs hs rs contacts checkers
    onlyCheckers signalInventory railInventory
  rw [← weight, cityCount] at charge
  rw [pin_moment] at source
  change 878624*blocks ≤ 32768*pins+error at source
  have scaled := Nat.mul_le_mul_left 163 source
  rw [Nat.mul_add, Nat.mul_left_comm 163 32768, ← Nat.mul_assoc 163 878624] at scaled
  have pinLoss : sheets*(163*pins) ≤ 1*(986580*(sheets*blocks)-reward) := by
    rw [Nat.one_mul, Nat.mul_left_comm]
    omega
  have h := GraphMomentTransfer.no_loss 32768 (163*878624) 1 sheets blocks
    (163*pins) (163*error) (986580*(sheets*blocks)-reward) scaled pinLoss
  omega

theorem normalized_no_threshold : 32185037728 * denominator = (32768 * 986580) * numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    32185037728*d < (32768*986580)*a := by
  change 1005782429*d < 1010257920*a at above
  omega

end MergedMixedBound
