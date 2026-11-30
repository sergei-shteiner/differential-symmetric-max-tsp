import Std

namespace RailTransfer

abbrev Edge := Nat × Nat

def selector : List Edge :=
  [(0,4),(0,6),(1,5),(1,7),(2,5),(2,6),(3,4),(3,7),(4,5)]

def selected (mask : Nat) (edges : List Edge) : List Edge :=
  ((edges.zip (List.range edges.length)).filter fun p => mask.testBit p.2).map Prod.fst

def degree (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun e => e.1 == v || e.2 == v).length

/-- Merge the two endpoint components of each edge. A repeated component
detects an undirected cycle, independently of the order of the edges. -/
def acyclicFrom (labels : List Nat) : List Edge → Bool
  | [] => true
  | (a,b) :: tail =>
    let x := labels[a]!
    let y := labels[b]!
    x != y && acyclicFrom (labels.map (fun c => if c = y then x else c)) tail

def socket (q v : Nat) : Nat := if v < 4 then q / 3^v % 3 else 0

def discrepancy (q pattern : Nat) : Nat :=
  ((List.range 4).map fun v =>
    if socket q v % 2 = (pattern / 2^v % 2) then 0 else 1).sum

def selectorValid (edges : List Edge) (q : Nat) : Bool :=
  (List.range 8).all fun v => degree edges v + socket q v ≤ 2

def deficit (edges : List Edge) (q : Nat) : Nat :=
  ((List.range 8).map fun v => 2 - (degree edges v + socket q v)).sum

def selectorCheck (edgeMask : Fin 512) (digits : Fin 81) : Bool :=
  let edges := selected edgeMask.val selector
  let q := digits.val
  !acyclicFrom (List.range 8) edges || !selectorValid edges q ||
    decide (min (discrepancy q 3) (discrepancy q 12) ≤ deficit edges q)

/-- All 512 internal edge masks and all 81 external degree vectors. -/
theorem selector_rounding : ∀ mask digits, selectorCheck mask digits = true := by
  native_decide

def contactDiscrepancy (q pattern : Nat) : Nat :=
  ((List.range 3).map fun v =>
    if socket q v % 2 = (pattern / 2^v % 2) then 0 else 1).sum

def contactCheck (edgeMask : Fin 512) (digits : Fin 81) : Bool :=
  let edges := selected edgeMask.val selector
  let q := digits.val
  let free := 2 - (degree edges 3 + socket q 3)
  !acyclicFrom (List.range 8) edges || !selectorValid edges q ||
    decide (min (contactDiscrepancy q 3) (contactDiscrepancy q 12) ≤
      deficit edges q - free)

/-- Only the circle ports and the left signal are decoded. The zero
incidences at the right signal socket 3 are excluded from the budget. -/
theorem contact_rounding : ∀ mask digits, contactCheck mask digits = true := by
  native_decide

def follows (p : List Nat) : Bool := (p.zip (p.drop 1)).all fun (a,b) =>
  selector.contains (min a b, max a b)

/-- Explicit Hamiltonian paths for both selector choices. -/
theorem selector_witnesses :
    follows [0,6,2,5,4,3,7,1] && follows [2,6,0,4,5,1,7,3] := by
  decide

def clique : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def hubCheck (edgeMask : Fin 64) (predicted : Fin 8) (spine : Fin 2) : Bool :=
  let edges := selected edgeMask.val clique
  let prediction := fun (v : Nat) => predicted.val / 2^v % 2
  let predictedIdle := ((List.range 3).map prediction).sum
  let discrepancies := ((List.range 3).map fun v =>
    if degree edges v % 2 = prediction v then 0 else 1).sum
  let z := 2 - (degree edges 3 + spine.val)
  decide (degree edges 3 + spine.val > 2 ∨
    (if predictedIdle % 2 = 0 then 1 else 0) ≤ discrepancies + z + (1-spine.val))

/-- The clique counts only deficits at its private vertex 3. -/
theorem clause_charge : ∀ mask predicted spine, hubCheck mask predicted spine = true := by
  native_decide

end RailTransfer
