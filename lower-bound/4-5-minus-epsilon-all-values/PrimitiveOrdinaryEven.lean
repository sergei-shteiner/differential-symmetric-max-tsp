import PrimitiveOrdinaryAssembly
import PrimitiveOrdinaryFactors

namespace PrimitiveOrdinary
open PrimitiveSource
open OrdinaryTourBitWork (Matrix)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

ordinary_certificate EvenProgram for (fun (n : Nat) (lib : OperationalEvenAssemble.Lib) (m : Matrix) =>
  @OperationalEvenProgram.step n lib m OperationalExteriorProgram.leaf)
  using [EvenAssemble, ReadGrid, MatrixReads, Circuits, FactorCompleted]

ordinary_certificate UniformEven for (fun (n : Nat) (m : Matrix) =>
  @OperationalUniformEven.step n OperationalExteriorProgram.leaf m) using [Templates, EvenProgram]

ordinary_certificate EvenAdapter for (fun (n : Nat) => (OperationalOrdinaryProgram.even n).step)
  using [UniformEven]

end PrimitiveOrdinary
#print axioms PrimitiveOrdinary.EvenProgram
#print axioms PrimitiveOrdinary.UniformEven
#print axioms PrimitiveOrdinary.EvenAdapter
