import glued_graph
import moment_transfer

namespace GluedBinaryBound
open GraphMomentTransfer GluedParityCertificate

def numerator : Nat := 11616661281
def denominator : Nat := 11665408000

theorem ceiling :
    (denominator-numerator) * binaryWidth 19999 1 wordCount edges.length 61 28 =
      denominator * binaryExcluded 19999 1 moments.1 moments.2 28 := by
  rw [uniform_moments, graph_valid.2.1]
  decide

theorem strict_improvement :
    numerator*14581760000 < 14520871599*denominator ∧
    numerator*100 > 99*denominator := by decide

end GluedBinaryBound
