import OperationalEvenAssemble
import OperationalExteriorProgram

/-! Run the exterior program and the final even-tour selector on positive
symmetric matrices. The examples supply cover and matching data explicitly.
Only the prefix of the internal library indexed by these rows is built. -/
namespace ExteriorProgramRegression
open OrdinaryTourBitWork (Matrix weights)
open OperationalExteriorProgram (Args Rows Edges)
open CenterBitDistances (Number)
open PathSplice (cycleCost)

private def matrix (n seed : Nat) : Matrix :=
  (List.range n).map fun i => (List.range n).map fun j =>
    let w := if i=j then 0 else 1 + ((3*min i j + 7*max i j + 5)*seed)%17
    (⟨w.bits,[]⟩ : Number)

private def exterior (m : Matrix) : Nat → Nat → OperationalExteriorProgram.State m → Option (List Nat × Nat)
  | _,used,.done xs => some (xs,used)
  | 0,_,_ => none
  | fuel+1,used,s => exterior m fuel (used+1) (OperationalExteriorProgram.step m s)

private def assembled (lib : OperationalEvenAssemble.Lib) (n : Nat) (m : Matrix) :
    Nat → Nat → OperationalEvenAssemble.State (OperationalExteriorProgram.leaf m) n m → Option (List Nat × Nat)
  | _,used,.done t => some (t.val,used)
  | 0,_,_ => none
  | fuel+1,used,s => assembled lib n m fuel (used+1) (OperationalEvenAssemble.step lib m (OperationalExteriorProgram.leaf m) s)

private inductive Outcome where | same | internal | external | tie

private def test (n : Nat) (rs : Rows) (mat ext : Edges) (seed : Nat) (outcome : Outcome) : IO (Nat × Nat) := do
  let m := matrix n seed
  let args : Args := (rs,mat,ext)
  let w := weights m
  let outside := OrdinaryTransferTours.raw w rs mat ext
  let meter := (OrdinaryExteriorBitWork.raw m rs mat ext).2
  let some (raw,rawSteps) := exterior m (18*meter) 0 (OperationalExteriorProgram.initial m args) |
    throw <| IO.userError "exterior program exhausted the proven fuel"
  unless raw == outside do
    throw <| IO.userError s!"exterior tour differs at n={n}, seed={seed}"
  let k := rs.foldl (fun u r => max u (r.length+1)) 0
  let lib := OrdinaryInternalRouteWork.patterns k
  let inside := OrdinaryTransferInternal.candidateAt 100 w rs
  let a := cycleCost w inside
  let b := cycleCost w outside
  let observed := match outcome with
    | .same => inside == outside
    | .internal => decide (b < a)
    | .external => decide (a < b)
    | .tie => (a == b) && (inside != outside)
  unless observed do throw <| IO.userError s!"fixture lost its intended winner at n={n}, seed={seed}"
  let candidate := if a ≤ b then outside else inside
  let expected := if candidate.isPerm (List.range n) then candidate else List.range n
  let some (tour,assemblySteps) := assembled lib n m 2000000 0
    (OperationalEvenAssemble.initial (OperationalExteriorProgram.leaf m) n m args) |
    throw <| IO.userError "assembled program exhausted the test fuel"
  unless tour == expected && 0 < cycleCost w expected do
    throw <| IO.userError s!"winner, tie order, or validity check differs at n={n}"

  IO.println s!"n={n} seed={seed} internal={a} exterior={b} rawSteps={rawSteps} assemblySteps={assemblySteps}"
  return (rawSteps,assemblySteps)

def run : IO Unit := do
  let rs := [[2,0,1],[5,3,4]]
  let mat := [(0,3),(1,5),(2,4)]
  let ext := [(0,5),(1,4),(2,3)]
  let checks := [test 4 [[1,3,2,0]] [(0,2),(1,3)] [] 3 .same,
    test 5 [[0,2,4,1,3]] [(0,1),(2,3)] [] 7 .same,
    test 6 rs mat ext 2 .internal, test 6 rs mat mat 4 .external, test 6 rs mat mat 6 .tie]
  let mut rawTotal := 0
  let mut assemblyTotal := 0
  for check in checks do
    let (a,b) ← check
    rawTotal := rawTotal+a
    assemblyTotal := assemblyTotal+b
  IO.println s!"Matched five reference cases in {rawTotal} exterior and {assemblyTotal} assembly steps."

end ExteriorProgramRegression

def main : IO Unit := ExteriorProgramRegression.run
