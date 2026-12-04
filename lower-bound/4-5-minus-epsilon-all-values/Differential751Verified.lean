import OrdinaryRationalSerialization
import OrdinaryLargeEven
import OrdinaryLargeFactorPolynomial
import OrdinaryTourTariffPolynomial

/-! A concrete deterministic 751/1000 differential tour on binary rational
input. The bound is uniform in the number of cities and in the signs, sizes
and ordering of the input entries. The bound here concerns the program's returned charge. See
OperationalExact751 for an independently counted execution below the cutoff. -/
namespace Differential751Verified
open Differential751Polynomial
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)

set_option maxHeartbeats 2000000
attribute [local irreducible] OrdinaryLargeFactorWork.budget OrdinaryCircuitBitWork.budget
  OrdinaryExteriorBitWork.budget OrdinaryInternalRouteWork.rowBound OrdinaryTemplateSetup.prepare
  OrdinaryLargeEven.budget OrdinaryParityBitWork.oddBound OrdinaryFiniteMatrix.maskBudget
  OrdinaryFiniteMatrix.checkBudget

private theorem finish_bounded : Bounded OrdinaryLargeEven.finishBudget := by
  have K : Bounded (fun n B => OrdinaryInternalRouteWork.rowBound 100 n B) := OrdinaryTourTariffPolynomial.internalRow 100
  have S : Bounded (fun n B => OrdinaryExteriorBitWork.budget n B) := OrdinaryTourTariffPolynomial.exterior
  have G := OrdinaryTourTariffPolynomial.check firstVar
  have W : Bounded (fun n B => 2*(OrdinaryTourBitWork.walkCharge n B n+40*(B+n+1)+2)) := by
    dsimp only [OrdinaryTourBitWork.walkCharge]
    checked_poly
  exact add (constant (OrdinaryTemplateSetup.cost 100))
    (add (add (add (add (add (constant 4)
      (multiply firstVar (add (add K (multiply (constant 2) firstVar)) (constant 4)))) S) W) G) (constant 5))

theorem even_bounded : Bounded OrdinaryLargeEven.budget := by
  have tests : Bounded (fun n _ => OrdinaryMaskBitWork.testBudget n n n+3) := by
    dsimp only [OrdinaryMaskBitWork.testBudget,OrdinaryMaskBitWork.ownerBudget]; checked_poly
  have factors := multiply (constant 3) OrdinaryLargeFactorPolynomial.bounded
  have cycles := OrdinaryTourTariffPolynomial.circuit firstVar (power 2 firstVar)
  have matrix := OrdinaryTourTariffPolynomial.mask firstVar
  unfold OrdinaryLargeEven.budget
  exact add (add (add (add (add (add factors cycles) matrix) (constant 1))
    (multiply firstVar tests)) finish_bounded) (constant 8)

theorem ordinary_bounded : Bounded (OrdinaryLargeParity.budget OrdinaryLargeEven.budget) := by
  let k := fun (n _ : Nat) => n-1
  have small : Bounded k := by dsimp only [k]; checked_poly
  have price := compose even_bounded small secondVar
  have accesses := add (multiply (constant 12) small) (constant 30)
  have matrix := OrdinaryTourTariffPolynomial.matrix small accesses
  have trial : Bounded (fun n B => OrdinaryLargeParity.trialBudget OrdinaryLargeEven.budget (k n B) B) :=
    add (add matrix price) (constant 2)
  have guesses := OrdinaryTourTariffPolynomial.odd small secondVar trial
  have guard := OrdinaryTourTariffPolynomial.check firstVar
  exact add (add (add (add (add (multiply (constant 3) firstVar) (constant 1)) even_bounded)
    guesses) guard) (constant 4)

/-- Executable entry point. The first projection is the itinerary. The second
is the charge computed by this program. -/
def run {n : Nat} (data : Input n) : List Nat × Nat :=
  Differential751Program.program (OrdinaryLargeParity.program OrdinaryLargeEven.program) data

/-- One computation returns a Hamiltonian tour of differential quality at
least 751/1000 and reports a polynomially bounded charge. The constants are independent
of both the instance and its encoding. The only hypotheses describe a
valid serialization and symmetry of the original rational weights. -/
theorem verified : ∃ A k : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
    Represents data w → (∀ i j,w i j=w j i) →
    let t := run data
    t.1.Perm (List.range n) ∧
    score w (shortest w).val+(751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
    t.2≤A*(payload data+1)^k :=
  full_bound _ _ (OrdinaryLargeParity.correct _ _ OrdinaryLargeEven.correct) ordinary_bounded

/-- Every rational instance has an accepted encoding, including tied and
negative weights. -/
theorem every_instance : ∃ A k : Nat, ∀ {n : Nat} (w : Instance n), (∀i j,w i j=w j i) →
    let input := OrdinaryRationalSerialization.encode w
    let t := run input
    t.1.Perm (List.range n) ∧
    score w (shortest w).val+(751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val)≤score w t.1 ∧
    t.2≤A*(payload input+1)^k := by
  obtain ⟨A,k,ok⟩ := verified
  exact ⟨A,k,fun w sym => ok _ w (OrdinaryRationalSerialization.valid w) sym⟩

end Differential751Verified
#print axioms Differential751Verified.verified
#print axioms Differential751Verified.every_instance
