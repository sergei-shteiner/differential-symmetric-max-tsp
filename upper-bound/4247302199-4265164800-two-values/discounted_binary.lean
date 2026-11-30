import merged_binary
import joint_flips

namespace DiscountedBinary
open MergedParityCertificate MergedPinKernel GraphMomentTransfer

def numerator : Nat := 4247302199
def denominator : Nat := 4265164800

/-- If l/k <= B/A <= h/k, then at least (k-h)A/k first-circle
zeros have an ordinary boundary and at least lA/k have two. -/
theorem discount_power (a b z l h k : Nat) (count : z+b=a) (upper : h≤k)
    (low : l*a≤k*b) (high : k*b≤h*a) :
    (k-h)*a ≤ k*z ∧ l*a ≤ k*b := by
  have mass : k*z + k*b = k*a := by rw [← Nat.mul_add, count]
  have split : (k-h)*a + h*a = k*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel upper]
  omega

theorem ceiling :
    (denominator-numerator)*binaryWidth 649 1 wordCount edges.length 61 28 =
      denominator*binaryExcluded 649 1 pinMass oddMass 28 := by
  rw [pin_moment, odd_moment, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*MergedBinaryBound.denominator < MergedBinaryBound.numerator*denominator ∧
      99*denominator < 100*numerator := by decide

theorem no_case (blocks pins odd ep eo sheets u changes rail loss reward : Nat)
    (sourcePins : pinMass*blocks ≤ wordCount*pins+ep)
    (sourceOdd : oddMass*blocks ≤ wordCount*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 651*changes ≤ 650*rail) (physical : u+rail ≤ 2*loss)
    (budget : 28*(reward+loss) = binaryBudgetNumerator 126 61 28*(sheets*blocks)) :
    28*((649*878624+1376256)*(sheets*blocks)) + 42598400*(28*reward) ≤
      42598400*(89712*(sheets*blocks)) + 28*(sheets*(649*ep+eo)) := by
  rw [pin_moment] at sourcePins
  rw [odd_moment] at sourceOdd
  simpa only [Nat.one_mul] using binary_no 649 1 32768 878624 1376256 blocks pins odd ep eo sheets
    u changes rail loss reward 126 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical budget

end DiscountedBinary
