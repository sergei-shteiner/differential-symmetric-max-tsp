import Std

namespace BipartitePredicate

def masks : List Nat := [25, 7, 22, 14, 25]
def five : List Nat := List.range 5
def choices : List Nat := List.range 32

def wt (x : Nat) : Nat :=
  (five.filter fun i => x.testBit i).length

def neighbours (u : Nat) : Nat :=
  five.foldl (fun acc i => if u.testBit i then acc ||| masks[i]! else acc) 0

def coverSize (x y : Nat) : Nat :=
  choices.foldl (fun best u =>
    if (u &&& x) = u then
      min best (wt x - wt u + wt (neighbours u &&& y))
    else best) 10

def loss (x y : Nat) : Nat := wt x + wt y - coverSize x y

/-- Store an actual independent subset of the odd vertices. -/
def witness (x y : Nat) : Nat × Nat :=
  choices.foldl (fun best u =>
    let v := y &&& (31 ^^^ neighbours u)
    if (u &&& x) = u ∧ wt best.1 + wt best.2 < wt u + wt v then
      (u,v)
    else best) (0,0)

def states : List (Nat × Nat) := choices.flatMap fun x => choices.map fun y => (x,y)

def evenStates : List (Nat × Nat) :=
  states.filter fun (x,y) => (wt x + wt y) % 2 == 0

def cutSize (x y : Nat) : Nat :=
  five.foldl (fun acc i =>
    let inside := wt (masks[i]! &&& y)
    acc + (if x.testBit i then 3 - inside else inside)) 0

theorem left_cubic : masks.all (fun z => wt z == 3) = true := by native_decide

theorem right_cubic :
    five.all (fun i => (masks.filter fun z => z.testBit i).length == 3) = true := by
  native_decide

theorem three_edge_connected :
    states.all (fun (x,y) =>
      (x == 0 && y == 0) || (x == 31 && y == 31) || decide (3 ≤ cutSize x y))
    = true := by native_decide

theorem even_count : evenStates.length = 512 := by native_decide

theorem independent_witnesses :
    evenStates.all (fun (x,y) =>
      let (u,v) := witness x y
      (u &&& x == u) && (v &&& y == v) && (neighbours u &&& v == 0) &&
      (wt u + wt v == loss x y)) = true := by native_decide

theorem histogram :
    (List.range 6).map (fun k => (evenStates.filter fun (x,y) =>
      loss x y == k).length) = [1,15,99,221,145,31] := by native_decide

theorem total_loss :
    (evenStates.map (fun (x,y) => loss x y)).sum = 1611 := by native_decide

theorem ceiling_ratio :
    (512 * 15 * 52 - 1611) * 133120 = 132583 * (512 * 15 * 52) := by decide

end BipartitePredicate
