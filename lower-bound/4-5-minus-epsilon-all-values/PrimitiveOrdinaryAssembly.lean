import PrimitiveOrdinaryCandidates
import PrimitiveOrdinaryExterior
import PrimitiveOrdinaryCheckedFrame

namespace PrimitiveOrdinary
open PrimitiveSource
open OrdinaryTourBitWork (Matrix)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

ordinary_certificate ExteriorAdapter for (fun m : Matrix => (OperationalExteriorProgram.leaf m).step)
  using [ExteriorProgram]

ordinary_certificate EvenAssemble for (fun (n : Nat) (lib : OperationalEvenAssemble.Lib) (m : Matrix) =>
  @OperationalEvenAssemble.step n lib m (OperationalExteriorProgram.leaf m))
  using [checkedAdapter,ExteriorAdapter,InternalTour,PrimitiveSource.exact_winner]

end PrimitiveOrdinary
