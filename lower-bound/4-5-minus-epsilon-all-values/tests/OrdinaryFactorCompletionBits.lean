import OrdinaryLargeFactorWork

/-! Small executable cross-checks for the factor code. Exercise the
production completion and output functions directly. A separate local
search test uses radius one so the test itself runs on a small machine. -/
open OrdinaryInitialOptimization OrdinaryColors OrdinaryTourBitWork
open private oneList twoList from OrdinaryLargeFactorWork
open OrdinaryFactorEdgeListBits (edgeListBits)

private def idOf (n : Nat) (e : Edge) : Option (EdgeId n) :=
  if hi : e.1<n then if hj : e.2<n then
    OrdinaryFactorLocalInput.cell ⟨e.1,hi⟩ ⟨e.2,hj⟩
  else none else none

private def prices (n : Nat) (cheap : Edge) : Matrix := (List.range n).map fun i =>
  (List.range n).map fun j =>
    if OrdinaryColors.edge i j=cheap then (⟨[],[true,true]⟩ : CenterBitDistances.Number)
    else ⟨[true,false,true],[]⟩

private def check (k n : Nat) (m : Matrix) (input : List (EdgeId n)) (expected : Option (List Edge)) : IO Unit := do
  let sorted := edgeListBits input
  unless sorted.1 == edgeList input.toFinset do
    throw (IO.userError "Input ordering failed to reproduce the canonical edge order")
  let out := if k=1 then oneList input else twoList m input
  let printed := edgeListBits out.1
  let ref := if k=1 then OrdinaryFactorCompletion.completeOne input.toFinset
    else OrdinaryFactorCompletion.completeTwo (weights m) input.toFinset
  unless printed.1 == edgeList ref do throw (IO.userError s!"Factor completion disagrees with reference: {printed.1}")
  if let some want := expected then
    unless printed.1 == want do throw (IO.userError s!"Wrong edges: {printed.1}, expected {want}")
  for i in List.range n do
    unless ((endpoints printed.1).count i)==k do throw (IO.userError s!"Incorrect degree at {i}")
  let limit := if k=1 then OrdinaryMatchingCompletionBits.budget n else OrdinaryFactorCompletionFull.twoBudget n 3
  unless out.2≤limit && printed.2≤OrdinaryFactorEdgeListBits.budget n do
    throw (IO.userError "Completion or output exceeded its stated budget")

def main : IO Unit := do
  let six := prices 6 (0,1)
  let matching : List Edge := [(2,5),(0,3)]
  check 1 6 six (matching.filterMap (idOf 6)) (some [(0,3),(1,4),(2,5)])
  check 1 6 six [] (some [(0,1),(2,3),(4,5)])
  let triangle : List Edge := [(1,2),(0,2),(0,1)]
  let four := prices 4 (0,1)
  check 2 4 four (triangle.filterMap (idOf 4)) (some [(0,2),(0,3),(1,2),(1,3)])
  check 2 4 four (triangle.reverse.filterMap (idOf 4)) (some [(0,2),(0,3),(1,2),(1,3)])
  check 2 5 (prices 5 (1,2)) (((3,4)::triangle).filterMap (idOf 5)) none
  check 2 6 six ([] : List (EdgeId 6)) (some [(0,1),(0,5),(1,2),(2,3),(3,4),(4,5)])
  -- The cheaper edge in the later cycle is chosen even when its endpoints
  -- have larger labels than every vertex of the earlier cycle.
  let twoTriangles : List Edge := [(4,5),(1,2),(3,5),(0,2),(3,4),(0,1)]
  let seven := prices 7 (4,5)
  check 2 7 seven (twoTriangles.filterMap (idOf 7)) (some [(0,1),(0,2),(1,2),(3,4),(3,5),(4,6),(5,6)])
  for k in [1,2] do
    let m := prices 4 (1,2)
    let run := OrdinaryFactorLocalComplexity.solve 1 k (fun e : EdgeId 4 => ((label e).1+2*(label e).2)%3)
    check k 4 m run.1.1 none
  IO.println "Verified nine factor completions, including two radius-one search outputs, canonical sorting and signed least-edge choices."
