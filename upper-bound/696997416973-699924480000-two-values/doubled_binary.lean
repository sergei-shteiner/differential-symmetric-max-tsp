import doubled_graph
import moment_transfer

namespace DoubledBinaryBound
open GraphMomentTransfer DoubledParityCertificate

def numerator : Nat := 696997416973
def denominator : Nat := 699924480000

theorem ceiling :
    (denominator-numerator) * binaryWidth 19999 1 wordCount edges.length 61 28 =
      denominator * binaryExcluded 19999 1 moments.1 moments.2 28 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*3932160000 < 3915717511*denominator ∧
    numerator*100 > 99*denominator := by decide


/-- Reward bound for every tour once local and source inequalities are supplied.
The two source errors refer to one decoded assignment. -/
theorem no_case (blocks pins odd pinError oddError sheets u changes rail loss reward : Nat)
    (sourcePins : moments.1*blocks ≤ wordCount*pins+pinError)
    (sourceOdd : moments.2*blocks ≤ wordCount*odd+oddError)
    (pinDamage : sheets*pins ≤ u+changes)
    (oddDamage : sheets*odd ≤ u+2*changes)
    (expansion : 20001*changes ≤ 20000*rail) (physical : u+rail ≤ 2*loss)
    (total : reward+loss = 8544*(sheets*blocks)) :
    1310720000*reward ≤ 11151958671568*(sheets*blocks) + sheets*(19999*pinError+oddError) := by
  rw [uniform_moments] at sourcePins sourceOdd
  change 2341584*blocks ≤ 32768*pins+pinError at sourcePins
  change 3670016*blocks ≤ 32768*odd+oddError at sourceOdd
  have full : 28*(reward+loss) = binaryBudgetNumerator 336 61 28*(sheets*blocks) := by
    rw [total]
    change 28*(8544*(sheets*blocks)) = 239232*(sheets*blocks)
    omega
  have h := binary_no 19999 1 32768 2341584 3670016 blocks pins odd pinError oddError sheets
    u changes rail loss reward 336 61 28 sourcePins sourceOdd pinDamage oddDamage expansion physical full
  simp only [Nat.one_mul] at h
  change 28*(46833008432*(sheets*blocks)) + 1310720000*(28*reward) ≤
    1310720000*(239232*(sheets*blocks)) + 28*(sheets*(19999*pinError+oddError)) at h
  omega

theorem normalized_no_threshold :
    11151958671568 * denominator = (1310720000 * 8544) * numerator := by decide

end DoubledBinaryBound
