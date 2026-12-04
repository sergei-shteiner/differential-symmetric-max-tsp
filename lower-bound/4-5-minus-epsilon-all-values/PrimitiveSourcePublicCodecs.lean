import PrimitiveSourceLargeCodecs

namespace PrimitiveSource
open Operational751Verified (parts)
open OrdinaryTourBitWork (Matrix)
set_option synthInstance.maxHeartbeats 100000

instance {m : Matrix} : Codec (OperationalExteriorProgram.leaf m).Memory :=
  inferInstanceAs (Codec (OperationalExteriorProgram.State m))
instance {n : Nat} : Codec (OperationalOrdinaryProgram.even n).Memory :=
  inferInstanceAs (Codec (Σ m : Matrix, OperationalUniformEven.State OperationalExteriorProgram.leaf n m))
instance {n : Nat} : Codec (OperationalPublic751.center n).Memory :=
  inferInstanceAs (Codec (OperationalRationalCenter.State n))
instance {n : Nat} : Codec (parts.small n).Memory := inferInstanceAs (Codec (OperationalExact751.State n))
instance {n : Nat} : Codec (parts.grid n).Memory :=
  inferInstanceAs (Codec (Operational751Remaining.GridState OperationalPublic751.center n))
instance {n : Nat} : Codec (parts.ordinary n).Memory :=
  inferInstanceAs (Codec (Σ m : Matrix, OperationalOddParity.State OperationalOrdinaryProgram.even n m))
instance {n : Nat} : Codec (parts.repair n).Memory := inferInstanceAs (Codec OperationalRepairMachine.State)

end PrimitiveSource
