import doubled_graph
import moment_transfer
import contact_core

namespace MixedPortBound
open DoubledParityCertificate GraphMomentTransfer

def numerator : Nat := 85145831
def denominator : Nat := 85524480

theorem budget : 2 * 2630880 = 336 * (2*(9*163+7*101) + 7*(16*101)) := by decide
theorem ceiling :
    (denominator-numerator)*(wordCount*2630880) = denominator*(163*moments.1) := by
  rw [uniform_moments]
  decide

theorem strict_improvement :
    numerator*87556096 < 87177447*denominator ∧ 99*denominator < 100*numerator := by decide

theorem no_case (blocks sheets pins error odd changes rails loss reward : Nat)
    (source : moments.1*blocks ≤ wordCount*pins + error)
    (damage : sheets*pins ≤ odd+changes) (expansion : 163*changes ≤ 101*rails)
    (physical : 163*odd+101*rails ≤ loss)
    (total : reward+loss = 2630880*(sheets*blocks)) :
    32768*reward ≤ 85826997648*(sheets*blocks)+sheets*(163*error) := by
  rw [uniform_moments] at source
  change 2341584*blocks ≤ 32768*pins+error at source
  have pinLoss : sheets*(163*pins) ≤ 1*loss := by
    rw [Nat.one_mul, Nat.mul_left_comm]
    omega
  have hs := Nat.mul_le_mul_left 163 source
  rw [Nat.mul_add, Nat.mul_left_comm 163 32768, ← Nat.mul_assoc 163 2341584] at hs
  have h := no_loss 32768 (163*2341584) 1 sheets blocks (163*pins) (163*error) loss hs pinLoss
  omega

theorem normalized_no_threshold : 85826997648*denominator = (32768*2630880)*numerator := by decide

theorem positive_gap (a d : Nat) (above : numerator*d < denominator*a) :
    85826997648*d < (32768*2630880)*a := by
  change 85145831*d < 85524480*a at above
  omega

end MixedPortBound
