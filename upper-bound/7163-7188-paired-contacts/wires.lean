import Std

namespace SubcubicParityGate

/-- An internal edge, including both its undirected endpoints and its reward. -/
structure Edge where
  a : Nat
  b : Nat
  w : Nat
  deriving Inhabited

def support : List Edge :=
  [⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,4,1⟩, ⟨1,3,2⟩, ⟨1,5,1⟩,
   ⟨2,3,1⟩, ⟨2,5,1⟩, ⟨3,4,1⟩, ⟨4,5,1⟩]

def selected (mask : Nat) : List Edge :=
  ((List.range support.length).zip support).filterMap fun (i,e) =>
    if mask.testBit i then some e else none

/-- Merge the components of each selected edge. Joining a component to itself
    witnesses a cycle. Components start out labelled by their singleton city. -/
def acyclic (edges : List Edge) : Bool :=
  (edges.foldlM (m := Option) (fun parts e => do
    let x ← parts[e.a]?
    let y ← parts[e.b]?
    if x == y then none else some (parts.map fun k => if k == y then x else k))
    (List.range 6)).isSome

def degree (edges : List Edge) (v : Nat) : Nat :=
  (edges.filter fun e => e.a == v || e.b == v).length

def compatible (edges : List Edge) (ports : Nat) : Bool :=
  acyclic edges && (List.range 6).all fun v =>
    degree edges v + (ports.testBit v).toNat ≤ 2

def defect (ports : Nat) : Nat :=
  (ports.testBit 0 && ports.testBit 2).toNat +
  (ports.testBit 1 && ports.testBit 3).toNat +
  (ports == 6 || ports == 9).toNat

/-- Exhaustive check over every subset of the nine positive internal edges
    and every mask of the four designated external wires. -/
theorem local_bound :
    ∀ (internal : Fin 512) (ports : Fin 16),
      compatible (selected internal.val) ports.val = true →
      ((selected internal.val).map Edge.w).sum + defect ports.val ≤ 7 := by
  native_decide

def reward (a b : Nat) : Nat :=
  ((support.filter fun e => e.a == min a b && e.b == max a b).map Edge.w).sum

def pathReward : List Nat → Nat
  | a :: b :: rest => reward a b + pathReward (b :: rest)
  | _ => 0

def honestPath (left right : Bool) : List Nat :=
  match left, right with
  | false, false => [0,2,5,4,3,1]
  | false, true  => [0,2,4,5,1,3]
  | true, false  => [2,0,4,5,3,1]
  | true, true   => [2,0,4,5,1,3]

/-- All four witnesses span the six cities, expose the intended pair of
    terminals and achieve the claimed reward, including in the unequal cases. -/
theorem path_witnesses : ∀ left right : Bool,
    let p := honestPath left right
    p.mergeSort = List.range 6 ∧
    p.head? = some (if left then 2 else 0) ∧
    p.getLast? = some (if right then 3 else 1) ∧
    pathReward p = (if left == right then 7 else 6) := by
  native_decide

end SubcubicParityGate
