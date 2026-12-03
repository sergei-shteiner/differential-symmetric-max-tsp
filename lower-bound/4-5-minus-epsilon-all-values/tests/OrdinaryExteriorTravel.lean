import OrdinaryExteriorBitWork

open PathSplice OrdinaryTourBitWork OrdinaryColors OrdinaryTwoColors OrdinaryTransferGeometry
  OrdinaryTransferMatchings OrdinaryTransferTours
open CenterBitDistances (Number)

private def picture (z : Forests) := (z.red.map Path.vertices,z.blue.map Path.vertices)

private def testTraversal (r : List (List Nat)) (f : Forest) (keys : List (Fin 5)) : IO Unit := do
  let measured := OrdinaryTravelBitWork.travelBits (OrdinaryTravelBitWork.plan r keys) f r
  let original := travel (planFor (blockOf r) (OrdinaryTransferAssignment.read keys)) f r
  unless picture measured.1 == picture original do
    throw <| IO.userError s!"row traversal changed result on {r}, keys {keys}"
  let n := max 12 (max r.flatten.length (cities f).length)
  unless measured.2 ≤ OrdinaryTravelBitWork.workBound n do
    throw <| IO.userError "traversal exceeded polynomial budget"

private def matrix (n seed : Nat) : Matrix := (List.range n).map fun i => (List.range n).map fun j =>
  let x := if i=j then 0 else ((min i j*3+max i j*7)*seed)%19
  (⟨x.bits,[]⟩ : Number)

private def testRaw (r : List (List Nat)) (mat ext : List Edge) (seed : Nat) : IO Unit := do
  let n := r.flatten.length
  let m := matrix n seed
  let v := OrdinaryExteriorBitWork.raw m r mat ext
  let ref := OrdinaryTransferTours.raw (weights m) r mat ext
  unless v.1 == ref do throw <| IO.userError s!"exterior tour differs on seed {seed}, {r}, {mat}, {ext}"
  unless v.1.isPerm (List.range n) do throw <| IO.userError "returned a non-tour on valid factors"
  unless v.2 ≤ OrdinaryExteriorBitWork.budget n 8 do throw <| IO.userError "exterior budget exceeded"

def main : IO Unit := do
  let samples : List (List (List Nat)) := [[],[[]],[[0]],[[1,0]],[[0,1,2]],[[5,1,3],[4,2,0]],
    [[0,1,2,3,4,5]],[[1,2,3,4],[5,6,7,0]],[[0,1,0,1],[9,9,10]],[[8,7,6,5,4,3,2,1,0]]]
  let forests : List Forest := [[],[.single 0],(List.range 12).map Path.single,
    matchForest [(0,2),(4,1),(3,5),(7,6),(8,9),(10,11)],
    [.chain 3 [2,1] 0,.chain 5 [6,7] 8,.single 4,.chain 9 [] 10]]
  let plans : List (List (Fin 5)) := [[],[0],[1],[2],[3],[4],[2,4],[1,0],[4,3]]
  for rs in samples do
    for f in forests do
      for keys in plans do testTraversal rs f keys
  let covers : List (List (List Nat)) := [[[0,1,2],[3,4,5]],[[5,2,0],[1,3,4]],[[0,2,1,3,5,4]]]
  let matchings : List (List Edge) := [[(0,1),(2,3),(4,5)],[(0,5),(1,4),(2,3)],[(0,3),(1,4),(2,5)]]
  for rs in covers do
    for mat in matchings do
      for ext in matchings do
        for seed in [0,1,3,9] do testRaw rs mat (outside rs ext) seed
  testRaw [] [] [] 0
  IO.println "450 traversal comparisons and 109 exterior-tour comparisons passed."
