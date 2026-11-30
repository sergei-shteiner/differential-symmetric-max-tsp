import transfer_rails

/-! Finite local tour rounding for reciprocal rail price 1012727/1012974.
Integer rewards use units of 1/1012974. A used external edge gives half its
reward to each endpoint device. The nine internal edges receive full price. -/
namespace WeightedSelector
open RailTransfer

abbrev R : Nat := 1012727
abbrev D : Nat := 1012974

structure Observation where
  contact : Bool
  mask : Fin 512
  digits : Fin 81
  deriving DecidableEq

def internalEdges (o : Observation) := selected o.mask.val selector

def signal (contact : Bool) (port : Nat) : Bool := contact && decide (2 ≤ port)

def feasible (o : Observation) : Bool :=
  let f := internalEdges o
  acyclicFrom (List.range 8) f && selectorValid f o.digits.val &&
    (List.range 4).all (fun i => socket o.digits.val i ≤ (if signal o.contact i then 2 else 1))

/-- Only the two internal edges at port 1 get price 2R in the contact.
All nine checker edges have price 2R. All other contact edges have price 2D. -/
def internalPrice (contact : Bool) (e : Edge) : Nat :=
  if contact && !(e.1 == 1 || e.2 == 1) then 2*D else 2*R

def halfPrice (contact : Bool) (i : Nat) := if signal contact i then D else R

def score (o : Observation) : Nat :=
  ((internalEdges o).map (internalPrice o.contact)).sum +
    ((List.range 4).map fun i => socket o.digits.val i * halfPrice o.contact i).sum

def budget (contact : Bool) : Nat := if contact then 12*D+4*R else 16*R

/-- True selects the 01 path and false the 23 path, with bits numbered from zero. -/
def predicted (top : Bool) (i : Nat) : Nat := (if top then 3 else 12) / 2^i % 2

def errorCount (o : Observation) (top signalOnly : Bool) : Nat :=
  ((List.range 4).filter fun i => signal o.contact i == signalOnly &&
    socket o.digits.val i % 2 != predicted top i).length

def weightedError (o : Observation) (top : Bool) : Nat :=
  R * errorCount o top false + D * errorCount o top true

def chooseTop (o : Observation) : Bool := decide (weightedError o true ≤ weightedError o false)

def rails (o : Observation) : Nat := errorCount o (chooseTop o) false
def signals (o : Observation) : Nat := errorCount o (chooseTop o) true

/-- Every acyclic binary forest mask and every compatible port degree vector
is checked. The selected state is deterministic, including ties. -/
theorem local_account : ∀ (role : Bool) (mask : Fin 512) (digits : Fin 81),
    let o := Observation.mk role mask digits
    feasible o = true → score o + R * rails o + D * signals o ≤ budget role := by
  native_decide

def numberFeasible (role : Bool) : Nat := Id.run do
  let mut total := 0
  for m in List.range 512 do
    for q in List.range 81 do
      if feasible ⟨role,⟨m % 512,Nat.mod_lt _ (by decide)⟩,⟨q % 81,Nat.mod_lt _ (by decide)⟩⟩ then total := total + 1
  return total

theorem feasible_counts : numberFeasible true = 5304 ∧ numberFeasible false = 3968 := by
  native_decide

def topPath : List Nat := [0,6,2,5,4,3,7,1]
def bottomPath : List Nat := [2,6,0,4,5,1,7,3]
def honest (role top : Bool) : Observation :=
  ⟨role, if top then 506 else 431, if top then 4 else 36⟩

def pathEdges (p : List Nat) : List Edge :=
  (p.zip (p.drop 1)).map fun (a,b) => (min a b, max a b)

/-- These are actual eight-city spanning paths. Their selected internal
edges agree with the masks, including their terminal degree requirements. -/
def pathCheck (role top : Bool) : Bool :=
  let o := honest role top
  let path := if top then topPath else bottomPath
  let f := internalEdges o
  path.length == 8 && (List.range 8).all path.contains && follows path &&
    (pathEdges path).length == f.length && (pathEdges path).all f.contains &&
    (List.range 8).all (fun i => degree f i + socket o.digits.val i == 2) &&
    (List.range 4).all (fun i => socket o.digits.val i == predicted top i) &&
    feasible o && chooseTop o == top && score o == budget role

theorem honest_paths : ∀ (role top : Bool), pathCheck role top = true := by decide

theorem honest_scores :
    score (honest true true) = 16206596 ∧ score (honest true false) = 16206596 ∧
    score (honest false true) = 16203632 ∧ score (honest false false) = 16203632 := by decide

/-- Add the concrete local inequalities without choosing the bit a second time. -/
theorem sum_accounts (os : List Observation) (valid : ∀ o ∈ os, feasible o = true) :
    (os.map score).sum + R * (os.map rails).sum + D * (os.map signals).sum ≤
      (os.map (fun o => budget o.contact)).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have h := local_account o.contact o.mask o.digits (valid o (by simp))
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    change score o + R * rails o + D * signals o ≤ budget o.contact at h
    omega

/-- A failed parity consumes a signal discrepancy, and a mismatched rail
consumes a rail discrepancy. This supplies the physical budget in
TernaryRailTransfer.majority_weighted_pins. -/
theorem physical_budget (os : List Observation) (u j lostScaled : Nat)
    (valid : ∀ o ∈ os, feasible o = true)
    (hubCharge : u ≤ (os.map signals).sum) (railCharge : j ≤ (os.map rails).sum)
    (loss : (os.map score).sum + lostScaled = (os.map (fun o => budget o.contact)).sum) :
    D*u + R*j ≤ lostScaled := by
  have allDevices := sum_accounts os valid
  have h := Nat.mul_le_mul_left D hubCharge
  have r := Nat.mul_le_mul_left R railCharge
  omega

/-- Sixteen physical contacts go with 35 checker devices. Forty-five contacts
per block give exactly the scaled budget used by the NO theorem. -/
theorem block_budget : (45:Nat)*(16*budget true+35*budget false) = 16*2324341845 := by decide

end WeightedSelector
