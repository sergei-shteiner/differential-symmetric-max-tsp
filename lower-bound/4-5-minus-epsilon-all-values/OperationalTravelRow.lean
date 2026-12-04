import OperationalTravelBatch
import OperationalTravelMoves

/-! Complete transfer for one cycle. Short rows retain the forest, and a
failed batch of triples uses the same fallback as the source. -/
namespace OperationalTravelRow
open OperationalTrace (Within)
open OrdinaryColors (Forest)
open OrdinaryTransferMoves (Move)
open OrdinaryTravelMoveBitWork (runBits)
open OrdinaryTravelRowBitWork (rowBits)
open private len from OrdinaryRequestBitWork
open private makeBatch from OrdinaryTravelRowBitWork

inductive State where
  | start (f : Forest) (r : List Nat) (i : Fin 5)
  | size (f : Forest) (r : List Nat) (i : Fin 5) (s : OperationalAssignmentLists.State Nat)
  | batch (f : Forest) (s : OperationalTravelBatch.State)
  | move (fallback : Forest) (s : OperationalTravelMoves.State)
  | done (m : Move)

def step : State → State
  | .start f r i => .size f r i (.length r 0)
  | .size f r i (.size n) =>
    if 3≤n then .batch f (.batch r n i,[]) else .done ⟨f,[]⟩
  | .size f r i s => .size f r i (OperationalAssignmentLists.step s)
  | .batch f (.result ts,[]) => .move f (.run f ts,[])
  | .batch f s => .batch f (OperationalTravelBatch.step s)
  | .move f (.moved m,[]) => .done (m.getD ⟨f,[]⟩)
  | .move f s => .move f (OperationalTravelMoves.step s)
  | .done m => .done m

theorem run (f : Forest) (r : List Nat) (i : Fin 5) :
    Within step (.start f r i) (.done (rowBits f r i).1) (4*(rowBits f r i).2) := by
  let n := (len r).1
  have one := Within.single (step:=step)
  have size := Within.lift (outer:=step) (State.size f r i)
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.length_steps r)
  have h := (one (.start f r i)).seq size
  have br := one (.size f r i (.size n))
  by_cases z : 3≤n
  · have b := Within.lift (outer:=step) (State.batch f)
      (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalTravelBatch.run r n i [])
    have m := Within.lift (outer:=step) (State.move f)
      (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
      (OperationalTravelMoves.run f (makeBatch r n i).1 [])
    simp only [step,z,if_true] at br
    have t := (((((h.seq br).seq b).seq (one _)).seq m).seq (one _))
    change 3 ≤ (len r).1 at z
    simp only [rowBits,z,if_true]
    exact t.mono (by dsimp only [n]; omega)
  · simp only [step,z,if_false] at br
    change ¬3 ≤ (len r).1 at z
    simp only [rowBits,z,if_false]
    exact (h.seq br).mono (by omega)

end OperationalTravelRow
#print axioms OperationalTravelRow.run
