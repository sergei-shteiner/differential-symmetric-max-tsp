import PrimitiveCenterVerified
import PrimitiveSourceDispatch
import PrimitiveOrdinaryProgram
import PrimitiveCostedTour

/-! A fixed finite program computes the published 751/1000 itinerary on
all symmetric rational instances. Its running time counts primitive
pointer instructions from a four-symbol input to a binary output tape. -/
namespace Primitive751Verified
open PrimitiveSource (Codec encode)
open PrimitiveTree (Expr)
open Operational751Verified (State)
open PrimitiveInput751 (Linked)

/-- A single finite constructor expression implements the actual public
source transition for every city count and every state. -/
theorem source_instruction : ∃ p : Expr, ∀ (n : Nat) (s : State n),
    p.eval [encode n,encode s] = encode (Operational751Verified.advance s) :=
  PrimitiveSource.public_advance_of_leaves PrimitiveSource.center_verified PrimitiveOrdinary.OddParity

/-- The sequential heap evaluator stops with a reference to the required tour. -/
theorem linked : Linked := by
  apply PrimitiveInput751.from_code PrimitiveSource.public_initial source_instruction
  obtain ⟨p,h⟩ := PrimitiveSource.public_view
  refine ⟨p,fun n s => ?_⟩
  have eq : PrimitiveSource.view s = PrimitiveInput751.observe s := by cases s <;> rfl
  rw [←eq]; exact h n s

/-- Tour validity, differential quality and a single polynomial bound
on the primitive operations of the program that prints that same tour. -/
theorem end_to_end : PrimitiveCostedTour.Statement := PrimitiveCostedTour.of_linked linked
end Primitive751Verified
#print axioms Primitive751Verified.source_instruction
#print axioms Primitive751Verified.linked
#print axioms Primitive751Verified.end_to_end
