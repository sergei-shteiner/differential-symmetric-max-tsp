import Operational751Remaining

/-! Run the real table and repair instructions on signed weights and
potential vectors with different word lengths. Empty and full grids share
the same execution path. Compare stored words as well as city order. -/
open CenterBitDistances (Number)
open OrdinaryTourBitWork (Matrix)

private def number (v : Int) : Number :=
  if v < 0 then ⟨[],v.natAbs.bits⟩ else ⟨v.natAbs.bits,[]⟩

private def words (m : Matrix) := m.map (List.map (fun x => (x.pos,x.neg)))

private def tables : Nat → OperationalResidualTables.State → Nat → Option (Matrix × Matrix × Nat)
  | _, (.done a b,[]), elapsed => some (a,b,elapsed)
  | 0, _, _ => none
  | fuel+1, s, elapsed => tables fuel (OperationalResidualTables.step s) (elapsed+1)

private def repair : Nat → OperationalRepairMachine.State → Nat → Option (List Nat × Nat)
  | _, (.cities out,[]), elapsed => some (out,elapsed)
  | 0, _, _ => none
  | fuel+1, s, elapsed => repair fuel (OperationalRepairMachine.step s) (elapsed+1)

private def check (n : Nat) (s : CenterResidualGrids.Source) : IO Unit := do
  let some (a,b,steps) := tables 1000000 (.beginGrids s n,[]) 0 |
    throw <| IO.userError "residual table test exhausted its fuel"
  let signed := CenterResidualGrids.materialize n (CenterResidualGrids.raw s)
  let clipped := CenterResidualGrids.materialize n (fun i j => CenterResidualGrids.clip (CenterResidualGrids.raw s i j))
  unless words a == words signed.1 && words b == words clipped.1 && steps ≤ 5*(signed.2+clipped.2)+3 do
    throw <| IO.userError "residual words or steps disagree"
  let ids := List.range n
  let tour : TourAlgorithm.Tour ids := ⟨ids,List.Perm.refl _⟩
  let some (out,ticks) := repair 1000000 (.guard a n tour.val,[]) 0 |
    throw <| IO.userError "repair test exhausted its fuel"
  let expected := OrdinaryRepairBitWork.guarded a tour
  unless out == expected.1.val && out.isPerm ids && ticks ≤ 8*expected.2 do
    throw <| IO.userError "signed repair itinerary or steps disagree"
  IO.println s!"n={n}, table transitions={steps}, repair transitions={ticks}"

def main : IO Unit := do
  check 0 ⟨[],[]⟩
  let matrix := ([[0,-4,9,3],[-4,0,2,7],[9,2,0,-5],[3,7,-5,0]] : List (List Int))
  check 4 ⟨matrix.map (List.map number), [number (-2),number 1,number 0,number 3]⟩
  check 2 ⟨[],[number 17]⟩
