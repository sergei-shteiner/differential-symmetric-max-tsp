import Lean

/-! The graph and pin witnesses are loaded from the accompanying text files.
The odd total is derived from the part size. Word coordinates are 1,...,15;
parallel edges are permitted and contribute separately to parity. -/
namespace ComponentParityCertificate

def partSize : Nat := 21
def expectedPins : Nat := 439200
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

def hubRows : List (List Nat) :=
  ((List.range partSize).map fun i => (edges.filter fun (u,_,_) => u == i).map fun (_,_,c) => c) ++
  ((List.range partSize).map fun i => (edges.filter fun (_,v,_) => v == i).map fun (_,_,c) => c)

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

theorem graph_valid :
    0 < partSize ∧ edges.length = 3*partSize ∧
    (edges.all fun (u,v,c) => u < partSize && v < partSize && 0 < c && c ≤ 15) = true ∧
    ((List.range partSize).all fun i =>
      hubValid ((edges.filter fun (u,_,_) => u == i).map fun (_,_,c) => c) &&
      hubValid ((edges.filter fun (_,v,_) => v == i).map fun (_,_,c) => c)) = true ∧
    ((List.range 16).all fun seed => oddMask (simplexWord seed) == 0) = true := by decide!

def card (mask : Nat) : Nat := bitSize mask (2*partSize)

def readPin (row : String) : Option (Nat × Nat) := do
  match row.splitOn " " with
  | [s,p] => return (← s.toNat?, ← p.toNat?)
  | _ => none

def pinTable : Std.HashMap Nat Nat := Id.run do
  let mut t : Std.HashMap Nat Nat := {}
  for row in (include_str "pin_witnesses.txt").splitOn "\n" do
    if let some (s,p) := readPin row then t := t.insert s p
  return t

def pinsFor (word : Nat) : Nat := pinTable.getD (oddMask word) 0

def validPins (word pins : Nat) : Bool :=
  (pins &&& oddMask word) == pins && card pins ≤ partSize &&
    edges.all fun (u,v,_) => !(pins.testBit u && pins.testBit (partSize+v))

theorem every_word_has_valid_pins :
    ((List.range wordCount).all fun w => validPins w (pinsFor w)) = true := by native_decide

theorem pins_are_odd_and_independent (w : Nat) (hw : w < wordCount) :
    validPins w (pinsFor w) = true :=
  (List.all_eq_true.mp every_word_has_valid_pins) w (List.mem_range.mpr hw)

def words := List.range wordCount
def pinCount (w : Nat) := card (pinsFor w)
def oddCount (w : Nat) := card (oddMask w)
def moments : Nat × Nat := ((words.map pinCount).sum, (words.map oddCount).sum)

theorem uniform_moments : moments = (expectedPins, partSize*wordCount) := by native_decide

theorem statistic_caps :
    words.all (fun w => decide (pinCount w ≤ partSize ∧ oddCount w ≤ 2*partSize)) = true :=
  by native_decide

end ComponentParityCertificate
