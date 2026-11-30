import cross_kernel
import moment_transfer

namespace SwitchedBinaryBound

open CrossParityCertificate CrossPinKernel GraphMomentTransfer

def numerator : Nat := 2904126271
def denominator : Nat := 2916352000

theorem ceiling :
    (denominator-numerator)*binaryWidth 997 3 wordCount edges.length 61 28 =
      denominator*binaryExcluded 997 3 pinMass oddMass 28 := by
  rw [pin_moment, odd_moment, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*13123584000 < 13068573703*denominator ∧
      99*denominator < 100*numerator := by decide

theorem no_case (blocks pins odd ep eo sheets u changes rail loss reward : Nat)
    (sourcePins : pinMass*blocks ≤ wordCount*pins+ep)
    (sourceOdd : oddMass*blocks ≤ wordCount*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 1003*changes ≤ 1000*rail) (physical : u+rail ≤ 2*loss)
    (budget : 28*(reward+loss) = binaryBudgetNumerator 252 61 28*(sheets*blocks)) :
    28*((997*1757520+3*2752512)*(sheets*blocks)) + 65536000*(28*reward) ≤
      65536000*(179424*(sheets*blocks)) + 28*(sheets*(997*ep+3*eo)) := by
  rw [pin_moment] at sourcePins
  rw [odd_moment] at sourceOdd
  exact binary_no 997 3 32768 1757520 2752512 blocks pins odd ep eo sheets
    u changes rail loss reward 252 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical budget

end SwitchedBinaryBound
