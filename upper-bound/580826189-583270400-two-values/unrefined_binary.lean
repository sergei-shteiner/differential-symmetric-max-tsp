import cross_kernel
import moment_transfer

namespace UnrefinedBinaryBound
open CrossParityCertificate CrossPinKernel GraphMomentTransfer

def numerator : Nat := 580826189
def denominator : Nat := 583270400

theorem ceiling :
    (denominator-numerator)*binaryWidth 399 1 wordCount edges.length 61 28 =
      denominator*binaryExcluded 399 1 pinMass oddMass 28 := by
  rw [pin_moment, odd_moment, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*8530329600 < 8494602451*denominator ∧
      99*denominator < 100*numerator := by decide

theorem no_case (blocks pins odd ep eo sheets u changes rail loss reward : Nat)
    (sourcePins : pinMass*blocks ≤ wordCount*pins+ep)
    (sourceOdd : oddMass*blocks ≤ wordCount*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 401*changes ≤ 400*rail) (physical : u+rail ≤ 2*loss)
    (budget : 28*(reward+loss) = binaryBudgetNumerator 252 61 28*(sheets*blocks)) :
    28*((399*1757344+2752512)*(sheets*blocks)) + 26214400*(28*reward) ≤
      26214400*(179424*(sheets*blocks)) + 28*(sheets*(399*ep+eo)) := by
  rw [pin_moment] at sourcePins
  rw [odd_moment] at sourceOdd
  simpa only [Nat.one_mul] using binary_no 399 1 32768 1757344 2752512 blocks pins odd ep eo sheets
    u changes rail loss reward 252 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical budget

end UnrefinedBinaryBound
