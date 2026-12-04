import OperationalUniformEven
import OperationalExteriorProgram

/-! Concrete operational implementation of the ordinary backend used in
the rational algorithm's large branch, on exactly its valid input domain. -/
namespace OperationalOrdinaryProgram
open Operational751Dispatch (Leaf)
open OrdinaryTourBitWork (Matrix Fits weights)
open TourAlgorithm (Tour cutoff)
open Differential751Program (parameter)

abbrev even := OperationalUniformEven.family OperationalExteriorProgram.leaf
abbrev leaf (n : Nat) : Leaf Matrix (Tour (List.range n)) := OperationalOddParity.leaf even n
abbrev budget := OperationalOddParity.budget OperationalUniformEven.budget

theorem even_time : OperationalOddParity.EvenTime even OrdinaryLargeEven.program OperationalUniformEven.budget :=
  OperationalUniformEven.even_time OperationalExteriorProgram.leaf OperationalExteriorProgram.call

theorem call (n B : Nat) (m : Matrix) (large : cutoff parameter ≤ n) (fit : Fits m n B)
    (sym : ∀ i j,weights m i j=weights m j i) (nn : ∀ i j,0≤weights m i j) :
    (leaf n).Call m (OrdinaryLargeParity.program OrdinaryLargeEven.program n m).1 (budget n B) :=
  OperationalOddParity.production even _ even_time n B large m fit sym nn

theorem bounded : Differential751Polynomial.Bounded budget :=
  OperationalOddParity.polynomial _ OperationalUniformEven.polynomial
end OperationalOrdinaryProgram
#print axioms OperationalOrdinaryProgram.call
#print axioms OperationalOrdinaryProgram.bounded
