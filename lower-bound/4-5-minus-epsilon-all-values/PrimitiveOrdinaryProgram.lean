import PrimitiveOrdinaryEven

/-! Source-to-constructor-program equality for the ordinary solver used by
the published rational algorithm, including odd contraction and expansion. -/
namespace PrimitiveOrdinary
open PrimitiveSource
open OrdinaryTourBitWork (Matrix)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

ordinary_certificate OddGuess for (fun (n : Nat) (m : Matrix) =>
  OperationalOddGuess.step (OperationalOrdinaryProgram.even n) m)
  using [EvenAdapter, ReadGrid, OddExpand]

ordinary_certificate GuessAdapter for (fun (n : Nat) (m : Matrix) =>
  (OperationalOddGuess.leaf (OperationalOrdinaryProgram.even n) m).step)
  using [OddGuess]

ordinary_certificate OddCatalog for (fun (n : Nat) (m : Matrix) =>
  OperationalOddCatalog.step (OperationalOddGuess.leaf (OperationalOrdinaryProgram.even n) m) n m)
  using [GuessAdapter, PrimitiveSource.exact_winner]

ordinary_certificate OddParity for (fun (n : Nat) (m : Matrix) =>
  OperationalOddParity.step OperationalOrdinaryProgram.even n m)
  using [checkedAdapter, EvenAdapter, OddCatalog]

end PrimitiveOrdinary
#print axioms PrimitiveOrdinary.OddParity
