import Std

/-! The only instance-specific inputs are these three constants and the edge list.
The odd total is derived from the part size. Word coordinates are 1,...,15;
parallel edges are permitted and contribute separately to parity. -/
namespace LabelledParityCertificate

def partSize : Nat := 14
def expectedPins : Nat := 292256
def wordCount : Nat := 2^15

abbrev Edge := Nat × Nat × Nat

def readRow (row : String) : Option Edge := do
  match row.splitOn " " with
  | [a,b,c] => return (← a.toNat?, ← b.toNat?, ← c.toNat?)
  | _ => none

def input : Option (List Edge) :=
  (((include_str "parity_edges.txt").splitOn "\n").filter (· != "")).mapM readRow

def edges : List Edge := input.getD []

def oddMask (word : Nat) : Nat :=
  edges.foldl (fun acc (u,v,c) =>
    if word.testBit (c-1) then acc ^^^ (1 <<< u) ^^^ (1 <<< (partSize+v)) else acc) 0

def hubValid (labels : List Nat) : Bool :=
  labels.length == 3 && labels.eraseDups.length == 3 && labels.foldl (· ^^^ ·) 0 == 0

def bitSize (n width : Nat) : Nat := ((List.range width).filter n.testBit).length

def simplexWord (seed : Nat) : Nat :=
  (List.range 15).foldl (fun mask i =>
    if (bitSize (seed &&& (i+1)) 4) % 2 == 1 then mask ||| (1 <<< i) else mask) 0

theorem graph_valid :
    input.isSome = true ∧ 0 < partSize ∧ edges.length = 3*partSize ∧
    (edges.all fun (u,v,c) => u < partSize && v < partSize && 0 < c && c ≤ 15) = true ∧
    ((List.range partSize).all fun i =>
      hubValid ((edges.filter fun (u,_,_) => u == i).map fun (_,_,c) => c) &&
      hubValid ((edges.filter fun (_,v,_) => v == i).map fun (_,_,c) => c)) = true ∧
    ((List.range 16).all fun seed => oddMask (simplexWord seed) == 0) = true := by decide!

def maskSize : Nat := 2^partSize
def full : Nat := maskSize-1

def sizes : Array Nat :=
  ((List.range maskSize).map fun i => bitSize i partSize).toArray

def nbs : Array Nat := ((List.range maskSize).map fun left =>
  edges.foldl (fun mask (u,v,_) => if left.testBit u then mask ||| (1 <<< v) else mask) 0).toArray

def card (mask : Nat) : Nat := sizes[mask &&& full]! + sizes[mask >>> partSize]!

def witness (syndrome : Nat) : Nat := Id.run do
  let left := syndrome &&& full
  let right := syndrome >>> partSize
  let mut u := left
  let mut best := 0
  let mut pins := 0
  for _ in [0:left+1] do
    let v := right ^^^ (right &&& nbs[u]!)
    let score := sizes[u]! + sizes[v]!
    if score > best then
      best := score
      pins := u ||| (v <<< partSize)
    if u == 0 then break
    u := (u-1) &&& left
  return pins

def pinTable : Std.HashMap Nat Nat := Id.run do
  let mut t : Std.HashMap Nat Nat := {}
  for w in [0:wordCount] do
    let s := oddMask w
    unless t.contains s do t := t.insert s (witness s)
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

end LabelledParityCertificate
