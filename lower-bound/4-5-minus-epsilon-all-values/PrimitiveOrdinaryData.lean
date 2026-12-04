import PrimitiveSourcePublicCodecs
import PrimitiveOrdinaryDerive
import PrimitiveInputExactAdd
import PrimitiveInputExactWinner

/-! Elementary list, city, edge, template and rounded-weight transitions used throughout the ordinary solver. -/
namespace PrimitiveOrdinary
open PrimitiveSource
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 250000

ordinary_certificate PathData for (@OperationalPathData.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate MatchingPredicates for (@OperationalMatchingPredicates.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate MatrixReads for (@OperationalMatrixReads.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate AssignmentListsNat for (@OperationalAssignmentLists.step Nat) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate AssignmentListsFive for (@OperationalAssignmentLists.step (Fin 5)) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate Templates for (@OperationalTemplates.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate PathScore for (@OperationalPathScore.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate RowRemove for (@OperationalRowRemove.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate FactorAlphabet for (@OperationalFactorAlphabet.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate FactorGrid for (@OperationalFactorGrid.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate FactorRound for (@OperationalFactorRound.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate FactorDegrees for (@OperationalFactorDegrees.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate FactorMoves for (@OperationalFactorMoves.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner]

ordinary_certificate CircuitEdges for (@OperationalCircuitEdges.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates]

ordinary_certificate MatchingEdgeOrder for (@OperationalMatchingEdgeOrder.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates]

ordinary_certificate TwoPaths for (@OperationalTwoPaths.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates]

ordinary_certificate TwoCollect for (@OperationalTwoCollect.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates]

ordinary_certificate OddExpand for (@OperationalOddExpand.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates,PathData]

ordinary_certificate ExteriorLists for (@OperationalExteriorLists.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,PathData]

ordinary_certificate TwoCuts for (@OperationalTwoCuts.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,PathData]

ordinary_certificate TravelGaps for (@OperationalTravelGaps.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,AssignmentListsFive,AssignmentListsNat]

ordinary_certificate AbsorbSplit for (@OperationalAbsorbSplit.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatrixReads,PathData]

end PrimitiveOrdinary
