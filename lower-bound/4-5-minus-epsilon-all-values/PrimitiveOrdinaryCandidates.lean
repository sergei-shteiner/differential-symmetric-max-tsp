import PrimitiveOrdinaryData
/-! Read a single matrix cell, construct a circuit or choose the interior
candidate. The exterior assignment and factor search are certified separately. -/
namespace PrimitiveOrdinary
open PrimitiveSource
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384
ordinary_certificate ShortRoute for (@OperationalShortRoute.step) using [PathScore,PrimitiveSource.exact_winner,PrimitiveSource.exact_add]
ordinary_certificate InternalTour for (@OperationalInternalTour.step) using [ShortRoute,TwoCuts,PathData,PathScore,PrimitiveSource.exact_winner]
ordinary_certificate CircuitWalk for (@OperationalCircuitWalk.step) using [MatchingPredicates]
ordinary_certificate Circuits for (@OperationalCircuits.step) using [CircuitEdges,CircuitWalk,MatchingPredicates]
ordinary_certificate ReadGrid for (fun (r : OperationalMatrixReads.Reader) =>
  OperationalGridBuild.step (OperationalMatrixReads.leaf r)) using [MatrixReads,PrimitiveSource.exact_winner]
end PrimitiveOrdinary
