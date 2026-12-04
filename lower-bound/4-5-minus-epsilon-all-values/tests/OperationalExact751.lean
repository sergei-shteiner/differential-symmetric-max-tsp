import OperationalExact751
import OperationalCounterBits

/-! Follow actual transitions to a stationary itinerary. A fixed fuel limit
guards the test itself. Check the observed transition count separately. -/
open OperationalExact751
open OrdinaryRationalExactWork (Input)
open RationalInput (Instance score)

private def drive {n : Nat} : Nat → Entry n → Nat → Option (List Nat × Nat)
  | _, .exactRun (.done tour), elapsed => some (tour,elapsed)
  | 0, _, _ => none
  | fuel+1, state, elapsed => drive fuel (tick state) (elapsed+1)

private def checkOne {n : Nat} (w : Instance n) (reversed : Bool) : IO Unit := do
  let entries := OrdinaryRationalSerialization.encode w
  let data : Input n := if reversed then entries.reverse else entries
  let some (tour,steps) := drive 1000000 (initial data) 0 |
    throw <| IO.userError s!"no itinerary within test fuel, n={n}"
  let certified := Differential751Verified.run data
  let cities := List.range n
  let optimum := cities.permutations.foldl (fun a t => max a (score w t)) (score w cities)
  unless tour == certified.1 && tour.isPerm cities && score w tour == optimum &&
      steps ≤ 10*certified.2 do
    throw <| IO.userError s!"tour, optimality or step-bound mismatch, n={n}"
  IO.println s!"n={n}, reversed={reversed}, transitions={steps}, source charge={certified.2}"

def main : IO Unit := do
  checkOne (n:=0) (fun _ _ => 0) false
  checkOne (OperationalCounterBits.instanceAt 10) false
  let w : Instance 4 := fun i j =>
    if i.val+j.val = 3 then (-7/3 : ℚ) else ((min i.val j.val + 2 : Nat) : ℚ) / 5
  checkOne w false
  checkOne w true
