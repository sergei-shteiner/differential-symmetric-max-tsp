import merged_kernel
import moment_transfer

namespace MergedBinaryBound
open GraphMomentTransfer MergedParityCertificate MergedPinKernel

def numerator : Nat := 130686684449
def denominator : Nat := 131235840000

theorem ceiling :
    (denominator-numerator) * binaryWidth 19999 1 wordCount edges.length 61 28 =
      denominator * binaryExcluded 19999 1 pinMass oddMass 28 := by
  rw [pin_moment, odd_moment, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*21872640000 < 21781137407*denominator ∧
    numerator*100 > 99*denominator := by decide


/-- Finite-error transfer. Budget denominators are retained because the
126-edge block has a nonintegral checker count before source repetition. -/
theorem no_case (blocks pins odd ep eo sheets u changes rail loss reward : Nat)
    (sourcePins : pinMass*blocks ≤ wordCount*pins+ep)
    (sourceOdd : oddMass*blocks ≤ wordCount*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 20001*changes ≤ 20000*rail) (physical : u+rail ≤ 2*loss)
    (total : 28*(reward+loss) = binaryBudgetNumerator 126 61 28*(sheets*blocks)) :
    28*((19999*878624+1376256)*(sheets*blocks)) + 1310720000*(28*reward) ≤
      1310720000*(89712*(sheets*blocks)) + 28*(sheets*(19999*ep+eo)) := by
  rw [pin_moment] at sourcePins
  rw [odd_moment] at sourceOdd
  simpa only [Nat.one_mul] using binary_no 19999 1 32768 878624 1376256 blocks pins odd ep eo sheets
    u changes rail loss reward 126 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical total

end MergedBinaryBound
