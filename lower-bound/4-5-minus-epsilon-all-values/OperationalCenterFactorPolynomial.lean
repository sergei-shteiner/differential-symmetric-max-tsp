import Differential751Polynomial
import OperationalCenterFactor

/-! Polynomial closure for the independently counted factor machine. The
degree, chart bit width and city count may be polynomial functions of the
two external size parameters. -/
namespace OperationalCenterFactor
open Differential751Polynomial (Bounded)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem polynomial {cities degree bits : Nat → Nat → Nat}
    (nc : Bounded cities) (dc : Bounded degree) (bc : Bounded bits) :
    Bounded (fun n U => budget (cities n U) (degree n U) (bits n U)) := by
  dsimp only [budget,OperationalCenterOptimize.unit,OperationalCenterReprice.budget,
    OperationalCenterCancellations.perRound,OperationalCenterWitness.budget,OperationalCenterDecode.unit,
    OperationalCityNames.budget,CenterBitScaling.passCost,CenterBitScan.scanBudget,CenterBitScan.cellBudget,
    CenterBitTranslation.sourceBudget,CenterBitReaders.readBudget]
  checked_poly
end OperationalCenterFactor
#print axioms OperationalCenterFactor.polynomial
