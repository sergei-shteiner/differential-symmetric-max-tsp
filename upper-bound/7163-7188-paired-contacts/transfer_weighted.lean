import transfer_rails

namespace WeightedRail
open RailTransfer

def contactEdges : List Edge := [(0,3),(0,5),(1,4),(1,5),(2,4),(2,5),(3,4)]

def reward (e : Edge) : Nat :=
  if [(0,3),(0,5),(1,4)].contains e then 1 else
  if [(1,5),(2,4),(2,5)].contains e then 2 else 0

def bit (n i : Nat) := n / 2^i % 2

def weightedCheck (isContact : Bool) (mask demand : Nat) : Bool := Id.run do
  let n := if isContact then 6 else 8
  let edges := selected mask (if isContact then contactEdges else selector)
  let s := fun i => if isContact then
    (if i < 2 then bit demand i else if i = 2 then demand / 4 else 0)
    else (if i < 4 then bit demand i else 0)
  let allowed := acyclicFrom (List.range n) edges &&
    (List.range n).all fun i => degree edges i + s i ≤ 2
  let internal := if isContact then (edges.map reward).sum else edges.length
  let extra := s 0 + s 1 + (if isContact then 2*s 2 else s 2 + s 3)
  let dist := fun pattern => ((List.range 4).map fun i =>
    if s i % 2 = bit pattern i then 0
    else if isContact && i == 2 then 2
    else if isContact && i == 3 then 0 else 1).sum
  return !allowed || decide (2*internal + extra + min (dist 3) (dist 12) ≤ 16)

theorem checker_account : ∀ (m : Fin 512) (s : Fin 16),
    weightedCheck false m.val s.val = true := by native_decide

theorem contact_account : ∀ (m : Fin 128) (s : Fin 12),
    weightedCheck true m.val s.val = true := by native_decide

def scoreOfPath (p : List Nat) := ((p.zip (p.drop 1)).map fun (a,b) =>
  reward (min a b, max a b)).sum

theorem path_scores :
    scoreOfPath [0,3,4,2,5,1] = 7 ∧ scoreOfPath [2,4,1,5,0,3] = 7 := by decide

end WeightedRail
