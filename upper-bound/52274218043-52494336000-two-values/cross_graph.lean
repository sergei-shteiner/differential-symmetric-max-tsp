import Lean

/-! The edge list is loaded as a kernel-checked literal from the accompanying text file.
The odd total is derived from the part size. Word coordinates are 1,...,15;
parallel edges are permitted and contribute separately to parity. -/
namespace CrossParityCertificate

def partSize : Nat := 336
def expectedPins : Nat := 7031840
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

/-- Each hub gets sixteen bit positions, one per possible edge label. -/
def incidenceMask : Nat :=
  edges.foldl (fun mask (u,v,c) =>
    (mask ||| (1 <<< (16*u+c))) ||| (1 <<< (16*(partSize+v)+c))) 0

def incidenceRows (mask : Nat) : List (List Nat) :=
  (List.range (2*partSize)).map fun i =>
    ((List.range 15).map (·+1)).filter (fun c => mask.testBit (16*i+c))

/- Cached candidate rows, with their equality to the actual incidence
    construction proved separately by reduction. The elaborator provides
    data only. -/
open Lean Elab Term in
elab "hubRows%" : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let mut rows : Array (List Nat) := Array.mkArray 672 []
  for line in (← IO.FS.readFile (dir / "parity_edges.txt")).splitOn "\n" do
    unless line.isEmpty do
      let some [u,v,c] := (line.splitOn " ").mapM String.toNat? | throwError "bad edge"
      rows := rows.modify u (c :: ·)
      rows := rows.modify (336+v) (c :: ·)
  return toExpr (rows.toList.map (fun xs => xs.mergeSort))

def hubRows : List (List Nat) := hubRows%

open Lean Elab Term in
elab "incidenceMask%" : term => do
  let ctx ← readThe Lean.Core.Context
  let dir := (System.FilePath.mk ctx.fileName).parent.getD "."
  let mut packed := 0
  for line in (← IO.FS.readFile (dir / "parity_edges.txt")).splitOn "\n" do
    unless line.isEmpty do
      let some [u,v,c] := (line.splitOn " ").mapM String.toNat? | throwError "bad edge"
      packed := (packed ||| (1 <<< (16*u+c))) ||| (1 <<< (16*(336+v)+c))
  return toExpr packed

private def packedIncidences : Nat := incidenceMask%

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem exact_mask : incidenceMask = packedIncidences := by decide!

/- Each certified row lists exactly the labels present on physical edges
at its vertex. The graph has 1,008 edges and three distinct labels per
hub on each side, so each listed incidence occurs exactly once. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hubRows_actual : hubRows = incidenceRows incidenceMask := by
  rw [exact_mask]
  decide!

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

private def honestWords : List Nat := [0, 21845, 26214, 13107, 30840, 11565, 7710, 19275, 32640, 10965, 6630, 19635, 2040, 21165, 24990, 13515]
private def lineTypes : List (List Nat) := [[1, 2, 3], [1, 4, 5], [1, 6, 7], [1, 8, 9], [1, 10, 11], [1, 12, 13], [1, 14, 15], [2, 4, 6], [2, 5, 7], [2, 8, 10], [2, 9, 11], [2, 12, 14], [2, 13, 15], [3, 4, 7], [3, 5, 6], [3, 8, 11], [3, 9, 10], [3, 12, 15], [3, 13, 14], [4, 8, 12], [4, 9, 13], [4, 10, 14], [4, 11, 15], [5, 8, 13], [5, 9, 12], [5, 10, 15], [5, 11, 14], [6, 8, 14], [6, 9, 15], [6, 10, 12], [6, 11, 13], [7, 8, 15], [7, 9, 14], [7, 10, 13], [7, 11, 12]]

set_option maxHeartbeats 0 in
private theorem rows_listed :
    hubRows.all (fun r => decide (r ∈ lineTypes)) = true := by decide!

set_option maxHeartbeats 0 in
private theorem honest_rows :
    honestWords.all (fun w => lineTypes.all (fun r => !(rowOdd w r))) = true := by decide!

private theorem zero_fold (w : Nat) (rs : List (List Nat))
    (ok : ∀ r ∈ rs, rowOdd w r = false) :
    rs.foldr (fun r v => 2*v + if rowOdd w r then 1 else 0) 0 = (0:Nat) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldr_cons, ih (fun x hx => ok x (by simp [hx])), ok r (by simp)]
    decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem graph_valid :
    0 < partSize ∧ edges.length = 3*partSize ∧
    (edges.all fun (u,v,c) => u < partSize && v < partSize && 0 < c && c ≤ 15) = true ∧
    hubRows.all hubValid = true ∧
    ((List.range 16).all fun seed => oddMask (simplexWord seed) == 0) = true  := by
  refine ⟨by decide, by decide, by decide!, by decide!, ?_⟩
  have precomp : (List.range 16).map simplexWord = honestWords := by decide!
  change (List.range 16).all ((fun w => oddMask w == 0) ∘ simplexWord) = true
  rw [← List.all_map, precomp]
  apply List.all_eq_true.mpr
  intro w hw
  apply beq_iff_eq.mpr
  apply zero_fold
  intro r hr
  have member := List.all_eq_true.mp rows_listed r hr
  have yes := List.all_eq_true.mp honest_rows w hw
  have cell := List.all_eq_true.mp yes r (of_decide_eq_true member)
  simpa using cell

def card (mask : Nat) : Nat := bitSize mask (2*partSize)

def validPins (word pins : Nat) : Bool :=
  (pins &&& oddMask word) == pins && card pins ≤ partSize &&
    edges.all fun (u,v,_) => !(pins.testBit u && pins.testBit (partSize+v))

def words := List.range wordCount
def oddCount (w : Nat) := card (oddMask w)

end CrossParityCertificate
