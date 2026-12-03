import Differential751Polynomial
import OrdinaryInternalRouteWork
import OrdinaryFiniteMatrix
import OrdinaryCircuitBitWork
import OrdinaryExteriorBitWork

/-! Polynomial certificates for the ordinary tour bookkeeping, stated
compositionally so the number of cities, width and subroutine tariff may
themselves come from larger, polynomially bounded expressions. -/
namespace OrdinaryTourTariffPolynomial
open Differential751Polynomial (Bounded)
open private perEnd from OrdinaryExteriorBitWork
open private ownerBudget splitUnit from OrdinaryAbsorbBitWork
open private batchBound from OrdinaryTravelRowBitWork

theorem internalRow (K : Nat) :
    Bounded (OrdinaryInternalRouteWork.rowBound K) := by
  change Bounded (fun n B => OrdinaryInternalRouteWork.rowBound K n B)
  dsimp only [OrdinaryInternalRouteWork.rowBound,OrdinaryInternalRouteWork.shortBound,
    OrdinaryCycleCutBitWork.cutBound,OrdinaryTourBitWork.walkCharge]
  checked_poly

theorem matrix {f g : Nat → Nat → Nat} (a : Bounded f) (b : Bounded g) :
    Bounded (fun n B => CenterResidualGrids.matrixBudget (f n B) (g n B)) := by
  dsimp only [CenterResidualGrids.matrixBudget]; checked_poly

theorem mask {f : Nat → Nat → Nat} (a : Bounded f) :
    Bounded (fun n B => OrdinaryFiniteMatrix.maskBudget (f n B)) := by
  dsimp only [OrdinaryFiniteMatrix.maskBudget,CenterResidualGrids.matrixBudget,
    OrdinaryMaskBitWork.testBudget,OrdinaryMaskBitWork.ownerBudget]; checked_poly

theorem check {f : Nat → Nat → Nat} (a : Bounded f) :
    Bounded (fun n B => OrdinaryFiniteMatrix.checkBudget (f n B)) := by
  dsimp only [OrdinaryFiniteMatrix.checkBudget]; checked_poly

theorem circuit {f g : Nat → Nat → Nat} (a : Bounded f) (b : Bounded g) :
    Bounded (fun n B => OrdinaryCircuitBitWork.budget (f n B) (g n B)) := by
  dsimp only [OrdinaryCircuitBitWork.budget,OrdinaryCircuitBitWork.stepBudget]; checked_poly

theorem odd {f g h : Nat → Nat → Nat} (a : Bounded f) (b : Bounded g) (c : Bounded h) :
    Bounded (fun n B => OrdinaryParityBitWork.oddBound (f n B) (g n B) (h n B)) := by
  dsimp only [OrdinaryParityBitWork.oddBound,OrdinaryParityBitWork.blockBound,
    OrdinaryParityBitWork.expansionBound,OrdinaryTourBitWork.walkCharge]
  checked_poly

theorem exterior : Bounded OrdinaryExteriorBitWork.budget := by
  change Bounded (fun n B => OrdinaryExteriorBitWork.budget n B)
  dsimp only [OrdinaryExteriorBitWork.budget,perEnd,OrdinaryTravelBitWork.planBudget,OrdinaryTravelBitWork.workBound,
    OrdinaryTravelBitWork.perRow,OrdinaryTravelRowBitWork.rowBudget,batchBound,
    OrdinaryTravelMoveBitWork.choiceBound,OrdinaryTravelResidualBitWork.budget,OrdinaryAbsorbBitWork.budget,
    splitUnit,ownerBudget,OrdinaryForestFinishWork.finishBound,OrdinaryTourBitWork.walkCharge,
    OrdinaryAssignmentBitWork.roundBound,OrdinaryAssignmentBitWork.perEdge,OrdinaryAssignmentBitWork.unitBudget,
    OrdinaryRequestBitWork.budget,OrdinaryMaskBitWork.ownerBudget]
  checked_poly

end OrdinaryTourTariffPolynomial
#print axioms OrdinaryTourTariffPolynomial.odd
#print axioms OrdinaryTourTariffPolynomial.exterior
