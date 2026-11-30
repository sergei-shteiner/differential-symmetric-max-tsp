import component_graph
import moment_transfer

namespace ComponentBinaryBound
open GraphMomentTransfer ComponentParityCertificate

def numerator : Nat := 21781137407
def denominator : Nat := 21872640000

theorem ceiling :
    (denominator-numerator) * binaryWidth 19999 1 wordCount edges.length 61 28 =
      denominator * binaryExcluded 19999 1 moments.1 moments.2 28 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*699924480000 < 696997416973*denominator ∧
    numerator*100 > 99*denominator := by decide


/-- Finite-error transfer. Budget denominators are retained because the
63-edge block has a nonintegral checker count before source repetition. -/
theorem no_case (blocks pins odd ep eo sheets u changes rail loss reward : Nat)
    (sourcePins : moments.1*blocks ≤ wordCount*pins+ep)
    (sourceOdd : moments.2*blocks ≤ wordCount*odd+eo)
    (pinDamage : sheets*pins ≤ u+changes) (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 20001*changes ≤ 20000*rail) (physical : u+rail ≤ 2*loss)
    (total : 28*(reward+loss) = binaryBudgetNumerator 63 61 28*(sheets*blocks)) :
    28*((19999*439200+688128)*(sheets*blocks)) + 1310720000*(28*reward) ≤
      1310720000*(44856*(sheets*blocks)) + 28*(sheets*(19999*ep+eo)) := by
  rw [uniform_moments] at sourcePins sourceOdd
  simpa only [Nat.one_mul] using binary_no 19999 1 32768 439200 688128 blocks pins odd ep eo sheets
    u changes rail loss reward 63 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical total

end ComponentBinaryBound
