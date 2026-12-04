import OperationalFactorFromMatrix

/-! Inspect stationary results after real transitions. Small precision and
radius make a successful exchange and an exhausted search affordable. -/
open OrdinaryTourBitWork (Matrix)
open OrdinaryRoundedTableWork (Table getUnary)
open OperationalFactorFromMatrix

private def prices {n : Nat} (p : Nat) (m : Matrix) : Nat → OperationalFactorPrices.State n →
    Option (Table n)
  | _, .done ts => some ts
  | 0, _ => none
  | fuel+1, s => prices p m fuel (OperationalFactorPrices.step p m s)

private def search {n : Nat} (q cap : Nat) (ts : Table n) : Nat → OperationalFactorSolve.State cap ts →
    Option (OrdinaryFactorLocalSolver.State n)
  | _, .done y => some y
  | 0, _ => none
  | fuel+1, s => search q cap ts fuel (OperationalFactorSolve.step q cap ts s)

private def solve {n cap : Nat} (q : Nat) (m : Matrix) : Nat → State n cap → Option (OrdinaryFactorLocalSolver.State n)
  | _, .done y => some y
  | 0, _ => none
  | fuel+1, s => solve q m fuel (step q m s)

def main : IO Unit := do
  let z := CenterBitDistances.zero
  let one : CenterBitDistances.Number := ⟨[true],[]⟩
  let neg : CenterBitDistances.Number := ⟨[],[true]⟩
  let m : Matrix := [[z,one,neg],[one,z,z],[neg,z,z]]
  let some ts := prices 2 m 100000 (OperationalFactorPrices.start 3) |
    throw <| IO.userError "no rounded table"
  unless ts == (OrdinaryRoundedTableWork.prepare 3 2 m).1 do
    throw <| IO.userError "rounded edge prices differ"
  let some result := search 1 1 ts 1000000 (OperationalFactorSolve.initial 1 ts) |
    throw <| IO.userError "candidate search did not halt"
  let expected := (OrdinaryFactorLocalComplexity.solve 1 1 (fun e => (getUnary ts e).1)).1
  unless result == expected && result.1.length == 1 && result.2 == 2 do
    throw <| IO.userError "wrong factor or score after a successful exchange and exhaustive search"
  let zeros : Matrix := List.replicate 3 (List.replicate 3 z)
  let some empty := solve 1 zeros 3100000 (initial 3 2) |
    throw <| IO.userError "zero instance did not halt at production precision"
  unless empty == selected 3 1 2 zeros && empty.1.isEmpty do
    throw <| IO.userError "wrong factor at production precision"
  IO.println "Rounded signed prices, selected a profitable edge, exhausted the exchange search and checked the zero matrix."
