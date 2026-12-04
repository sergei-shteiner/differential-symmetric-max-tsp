import PrimitiveSourcePublicCodecs
import PrimitiveOrdinaryDerive
import PrimitiveInputExactAdd
import PrimitiveInputExactWinner
import PrimitiveOrdinaryData

/-! Local factor search, matching and cycle-cover completion. -/
namespace PrimitiveOrdinary
open PrimitiveSource
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 250000

ordinary_certificate FactorScoring for (@OperationalFactorScoring.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorMoves]

ordinary_certificate FactorPrices for (@OperationalFactorPrices.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorGrid,FactorRound]

ordinary_certificate FactorTest for (@OperationalFactorTest.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorDegrees,FactorMoves,FactorScoring]

ordinary_certificate FactorSolve for (@OperationalFactorSolve.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorDegrees,FactorMoves,FactorScoring,FactorTest]

ordinary_certificate FactorFromMatrix for (@OperationalFactorFromMatrix.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorDegrees,FactorGrid,FactorMoves,FactorPrices,FactorRound,FactorScoring,FactorSolve,FactorTest]

ordinary_certificate MatchingCompletion for (@OperationalMatchingCompletion.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorMoves,MatchingEdgeOrder,MatchingPredicates]

ordinary_certificate MatchingFromMatrix for (@OperationalMatchingFromMatrix.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorDegrees,FactorFromMatrix,FactorGrid,FactorMoves,FactorPrices,FactorRound,FactorScoring,FactorSolve,FactorTest,MatchingCompletion,MatchingEdgeOrder,MatchingPredicates]

ordinary_certificate TwoDecode for (@OperationalTwoDecode.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,MatchingPredicates,TwoPaths]

ordinary_certificate TwoRows for (@OperationalTwoRows.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,PathData,RowRemove,TwoCuts]

ordinary_certificate TwoCompletion for (@OperationalTwoCompletion.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,MatchingEdgeOrder,MatchingPredicates,PathData,RowRemove,TwoCollect,TwoCuts,TwoDecode,TwoPaths,TwoRows]

ordinary_certificate FactorCompleted for (@OperationalFactorCompleted.step) using [PrimitiveSource.exact_add,PrimitiveSource.exact_winner,FactorAlphabet,FactorDegrees,FactorFromMatrix,FactorGrid,FactorMoves,FactorPrices,FactorRound,FactorScoring,FactorSolve,FactorTest,MatchingCompletion,MatchingEdgeOrder,MatchingFromMatrix,MatchingPredicates,PathData,RowRemove,TwoCollect,TwoCompletion,TwoCuts,TwoDecode,TwoPaths,TwoRows]

end PrimitiveOrdinary
