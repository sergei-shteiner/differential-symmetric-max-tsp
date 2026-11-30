import Lean

/-! The edge list is loaded as a kernel-checked literal from the accompanying text file.
The odd total is derived from the part size. Word coordinates are 1,...,15;
parallel edges are permitted and contribute separately to parity. -/
namespace CrossParityCertificate

def partSize : Nat := 168
def expectedPins : Nat := 3515456
def wordCount : Nat := 2^15

abbrev Edge := Nat × Nat × Nat

/- Elaborate the input as a literal list so kernel reduction verifies the graph
without repeatedly parsing its text. The elaborator supplies data, never a proof. -/
open Lean Elab Term in
elab "includeEdges " file:str : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let contents ← IO.FS.readFile (dir / file.getString)
  let mut rows : Array (Nat × Nat × Nat) := #[]
  for line in contents.splitOn "\n" do
    unless line.isEmpty do
      match (line.splitOn " ").mapM String.toNat? with
      | some [u,v,c] => rows := rows.push (u,v,c)
      | _ => throwError "invalid edge row {line}"
  return toExpr rows.toList

def edges : List Edge := includeEdges "parity_edges.txt"

/-- The order within a row is immaterial to parity. Each physical edge is
    inserted once at its left hub and once at its right hub. -/
def incidenceRows (index : Edge → Nat) : List (List Nat) :=
  (edges.foldl (fun (rows : Array (List Nat)) e =>
    rows.modify (index e) (e.2.2 :: ·)) (Array.mkArray partSize [])).toList

/- Cached candidate rows, with their equality to the actual incidence
    construction proved separately by reduction. The elaborator provides
    data only. -/
open Lean Elab Term in
elab "hubRows%" : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let mut rows : Array (List Nat) := Array.mkArray 336 []
  for line in (← IO.FS.readFile (dir / "parity_edges.txt")).splitOn "\n" do
    unless line.isEmpty do
      let some [u,v,c] := (line.splitOn " ").mapM String.toNat? | throwError "bad edge"
      rows := rows.modify u (c :: ·)
      rows := rows.modify (168+v) (c :: ·)
  return toExpr rows.toList

def hubRows : List (List Nat) := hubRows%

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hubRows_actual : hubRows = incidenceRows (·.1) ++ incidenceRows (·.2.1) := by decide!

def rowOdd (word : Nat) (row : List Nat) : Bool :=
  ((row.filter fun c => word.testBit (c-1)).length % 2) == 1

def oddMask (word : Nat) : Nat :=
  hubRows.foldr (fun row rest => 2*rest + if rowOdd word row then 1 else 0) 0

def hubValid (labels : List Nat) : Bool :=
  labels.length == 3 && labels.eraseDups.length == 3 && labels.foldl (· ^^^ ·) 0 == 0

def bitSize (n width : Nat) : Nat := ((List.range width).filter n.testBit).length

def simplexWord (seed : Nat) : Nat :=
  (List.range 15).foldl (fun mask i =>
    if (bitSize (seed &&& (i+1)) 4) % 2 == 1 then mask ||| (1 <<< i) else mask) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem graph_valid :
    0 < partSize ∧ edges.length = 3*partSize ∧
    (edges.all fun (u,v,c) => u < partSize && v < partSize && 0 < c && c ≤ 15) = true ∧
    hubRows.all hubValid = true ∧
    ((List.range 16).all fun seed => oddMask (simplexWord seed) == 0) = true  := by
  refine ⟨by decide, by decide, by decide!, by decide!, ?_⟩
  let honest : List Nat := [0, 21845, 26214, 13107, 30840, 11565, 7710, 19275, 32640, 10965, 6630, 19635, 2040, 21165, 24990, 13515]
  have precomp : (List.range 16).map simplexWord = honest := by decide!
  change (List.range 16).all ((fun w => oddMask w == 0) ∘ simplexWord) = true
  rw [← List.all_map, precomp]
  decide!

def card (mask : Nat) : Nat := bitSize mask (2*partSize)

def validPins (word pins : Nat) : Bool :=
  (pins &&& oddMask word) == pins && card pins ≤ partSize &&
    edges.all fun (u,v,_) => !(pins.testBit u && pins.testBit (partSize+v))

def words := List.range wordCount
def oddCount (w : Nat) := card (oddMask w)

end CrossParityCertificate
