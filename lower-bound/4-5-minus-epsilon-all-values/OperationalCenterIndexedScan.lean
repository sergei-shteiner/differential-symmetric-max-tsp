import OperationalCenterConcrete
import OperationalCenterScanRelabel
import OperationalCityNames

/-! Start the complete cycle search from the order of the instance.
The output uses binary city names and contains the production witness
in the same order, including its distinguished start vertex. -/
namespace OperationalCenterIndexedScan
open OperationalTrace (Within)
open CenterBitReaders (Cells concrete)
open FourFifthsSolver (vertices vertex_values)
open CenterBitSeed (key)
open OperationalCenterScanRelabel (namedWitness concrete_names)

inductive State where
  | labels (sub : OperationalCityNames.State)
  | scan (sub : OperationalCenterConcrete.State)
  | done (result : Option OperationalCenterCycleScan.Witness)

def start (n : Nat) : State := .labels (OperationalCityNames.start n)
def step (t : Cells) : State → State
  | .labels (.done ns) => .scan (OperationalCenterConcrete.start ns)
  | .labels s => .labels (OperationalCityNames.step s)
  | .scan (.done result) => .done result
  | .scan s => .scan (OperationalCenterConcrete.step t s)
  | .done result => .done result

theorem concrete_steps (n : Nat) (t : Cells) :
    let ref := concrete (vertices n) key t
    Within (step t) (start n) (.done (ref.1.map (namedWitness key)))
      (OperationalCityNames.budget n + 12*ref.2+2) := by
  let names := (List.range n).map Nat.bits
  have ids : names=(vertices n).map key := by
    simp [names,←vertex_values n,List.map_map,Function.comp_def,key]
  have gen := Within.lift (outer := step t) State.labels
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCityNames.names_steps n)
  have scan := Within.lift (outer := step t) State.scan
    (fun s => by cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalCenterConcrete.concrete_steps names t)
  have out := ((gen.seq (Within.single (step := step t) (.labels (.done names)))).seq scan).seq
    (Within.single (step := step t) (.scan (.done (concrete names id t).1)))
  change Within (step t) (start n) (State.done (concrete names id t).1)
    (OperationalCityNames.budget n+1 + 12*(concrete names id t).2+1) at out
  rw [ids,concrete_names] at out
  exact out.mono (by omega)
end OperationalCenterIndexedScan
#print axioms OperationalCenterIndexedScan.concrete_steps
