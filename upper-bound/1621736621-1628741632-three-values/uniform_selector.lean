import transfer_rails

/-! The eight-city selector for any two integral accounting units R ≤ D.
The prices D and R multiply the signal and rail coefficients respectively.
An external incidence receives half the reward of its physical edge. -/
namespace UniformWeightedSelector
open RailTransfer

structure Observation where
  contact : Bool
  mask : Fin 512
  digits : Fin 81
  deriving DecidableEq

def internalEdges (o : Observation) := selected o.mask.val selector

def isSignal (contact : Bool) (port : Nat) := contact && decide (2 ≤ port)

def feasible (o : Observation) : Bool :=
  let f := internalEdges o
  acyclicFrom (List.range 8) f && selectorValid f o.digits.val &&
    (List.range 4).all (fun i => socket o.digits.val i ≤ (if isSignal o.contact i then 2 else 1))

/-- In a contact, internal edges away from port 1 have price 2D.
The remaining internal edges and every checker edge have price 2R. -/
def isSignalEdge (contact : Bool) (e : Edge) := contact && !(e.1 == 1 || e.2 == 1)

def coefficient (o : Observation) (signal : Bool) : Nat :=
  2*((internalEdges o).filter (fun e => isSignalEdge o.contact e == signal)).length +
  (((List.range 4).filter (fun i => isSignal o.contact i == signal)).map
    (socket o.digits.val)).sum

def signalBudget (contact : Bool) : Nat := if contact then 12 else 0
def railBudget (contact : Bool) : Nat := if contact then 4 else 16

def score (R D : Nat) (o : Observation) := D*coefficient o true + R*coefficient o false
def budget (R D : Nat) (contact : Bool) := D*signalBudget contact + R*railBudget contact

/-- An explicit edge-by-edge calculation of the same two coefficients
checks the connection between the arithmetic score and the physical prices. -/
private theorem sum_internal (R D : Nat) (contact : Bool) (edges : List Edge) :
    (edges.map (fun e => if isSignalEdge contact e then 2*D else 2*R)).sum =
      D*(2*(edges.filter (fun e => isSignalEdge contact e == true)).length) +
      R*(2*(edges.filter (fun e => isSignalEdge contact e == false)).length) := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    cases h : isSignalEdge contact e <;>
      simp [h, Nat.mul_add, Nat.mul_succ, Nat.mul_comm 2 R, Nat.mul_comm 2 D] <;> omega

private theorem sum_ports (R D : Nat) (o : Observation) (ports : List Nat) :
    (ports.map (fun i => if isSignal o.contact i then D*socket o.digits.val i
      else R*socket o.digits.val i)).sum =
      D*((ports.filter (fun i => isSignal o.contact i == true)).map (socket o.digits.val)).sum +
      R*((ports.filter (fun i => isSignal o.contact i == false)).map (socket o.digits.val)).sum := by
  induction ports with
  | nil => simp
  | cons i tail ih =>
    cases h : isSignal o.contact i <;> simp [h, ih, Nat.mul_add] <;> omega

theorem physical_score (R D : Nat) (o : Observation) :
    (score R D o) =
      ((internalEdges o).map (fun e => if isSignalEdge o.contact e then 2*D else 2*R)).sum +
      ((List.range 4).map (fun i => if isSignal o.contact i then D*socket o.digits.val i
          else R*socket o.digits.val i)).sum := by
  rw [sum_internal, sum_ports]
  simp only [score, coefficient, Nat.mul_add]
  omega

/-- The two paths expose ports 01 and 23 respectively. -/
def predicted (top : Bool) (i : Nat) : Nat := (if top then 3 else 12) / 2^i % 2

def errors (o : Observation) (top signal : Bool) : Nat :=
  ((List.range 4).filter fun i => isSignal o.contact i == signal &&
    socket o.digits.val i % 2 != predicted top i).length

/-- Minimize signal error first, then rail error. For a checker all signal
errors are zero. A complete tie always selects the 01 profile. -/
def chooseTop (o : Observation) : Bool :=
  decide (errors o true true < errors o false true ∨
    (errors o true true = errors o false true ∧ errors o true false ≤ errors o false false))

def signals (o : Observation) := errors o (chooseTop o) true
def rails (o : Observation) := errors o (chooseTop o) false

/-- Indexed by the four base-three external degrees. The columns bound every
internal edge, and the internal edges away from port 1, respectively. -/
private def envelopeAll : List Nat := [
  7,7,6,7,7,6,6,6,5, 7,6,5,6,6,5,5,5,4, 6,5,4,5,5,4,4,4,3,
  7,6,5,6,6,5,5,5,4, 7,6,5,6,5,4,5,4,3, 6,5,4,5,4,3,4,3,2,
  6,5,4,5,5,4,4,4,3, 6,5,4,5,4,3,4,3,2, 5,4,3,4,3,2,3,2,1]
private def envelopeSignal : List Nat := [
  6,6,5,6,6,5,6,6,5, 5,5,4,5,5,4,5,5,4, 4,4,3,4,4,3,4,4,3,
  5,5,4,5,5,4,5,5,4, 5,4,3,5,4,3,5,4,3, 4,3,2,4,3,2,4,3,2,
  4,4,3,4,4,3,4,4,3, 4,3,2,4,3,2,4,3,2, 3,2,1,3,2,1,3,2,1]

private def allBound (d : Fin 81) := envelopeAll[d.val]?.getD 0
private def signalBound (role : Bool) (d : Fin 81) :=
  if role then envelopeSignal[d.val]?.getD 0 else 0
private def portsFit (small large : Fin 81) : Prop :=
  ∀ i : Fin 4, socket small.val i.val ≤ socket large.val i.val
private instance (small large : Fin 81) : Decidable (portsFit small large) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, socket small.val i.val ≤ socket large.val i.val))

private def coreEdges (m : Fin 512) := selected m.val selector
private def coreValid (m : Fin 512) :=
  acyclicFrom (List.range 8) (coreEdges m) && selectorValid (coreEdges m) 0

private def capacity (m : Fin 512) : Fin 81 :=
  let room := fun v => 2 - degree (coreEdges m) v
  ⟨(room 0 + 3*room 1 + 9*room 2 + 27*room 3) % 81, Nat.mod_lt _ (by decide)⟩

private def inside (role : Bool) (m : Fin 512) (signal : Bool) :=
  ((coreEdges m).filter (fun e => isSignalEdge role e == signal)).length
private def outside (role : Bool) (d : Fin 81) (signal : Bool) :=
  (((List.range 4).filter (fun i => isSignal role i == signal)).map (socket d.val)).sum
private def portLegal (role : Bool) (d : Fin 81) : Bool :=
  (List.range 4).all (fun i => socket d.val i ≤ (if isSignal role i then 2 else 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem mask_certificate : ∀ (m : Fin 512), coreValid m = true →
    (∀ i : Fin 4, degree (coreEdges m) i.val + socket (capacity m).val i.val = 2) ∧
    ∀ role : Bool, inside role m true ≤ signalBound role (capacity m) ∧
      inside role m true + inside role m false ≤ allBound (capacity m) := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem antitone_certificate : ∀ (q c : Fin 81), portsFit q c →
    allBound c ≤ allBound q ∧ ∀ role : Bool, signalBound role c ≤ signalBound role q := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem port_certificate : ∀ (role : Bool) (q : Fin 81), portLegal role q = true →
    let o := Observation.mk role 0 q
    2*signalBound role q + outside role q true + signals o ≤ signalBudget role ∧
    2*allBound q + outside role q true + signals o + outside role q false + rails o ≤
      signalBudget role + railBudget role := by decide

/-- One fixed profile works at both parameter endpoints. The mask certificate
checks the nine-edge forest once; the port certificate prices the choice of
mode at each external degree vector. An antitone table joins the two facts. -/
theorem local_endpoints : ∀ (contact : Bool) (mask : Fin 512) (digits : Fin 81),
    let o := Observation.mk contact mask digits
    feasible o = true →
      coefficient o true + signals o ≤ signalBudget contact ∧
      (coefficient o true + signals o) + (coefficient o false + rails o) ≤
        signalBudget contact + railBudget contact := by
  intro role m q
  dsimp only
  intro h
  change ((acyclicFrom (List.range 8) (coreEdges m) && selectorValid (coreEdges m) q.val) &&
    portLegal role q) = true at h
  obtain ⟨forest, legal⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨acyclic, deg⟩ := Bool.and_eq_true_iff.mp forest
  have degrees : ∀ i ∈ List.range 8, degree (coreEdges m) i + socket q.val i ≤ 2 := by
    simpa [selectorValid, List.all_eq_true] using deg
  have core : coreValid m = true := by
    unfold coreValid
    apply Bool.and_eq_true_iff.mpr
    refine ⟨acyclic, ?_⟩
    simp only [selectorValid, List.all_eq_true, decide_eq_true_eq]
    intro i hi
    have := degrees i hi
    have empty : socket 0 i = 0 := by simp [socket]
    omega
  obtain ⟨rooms, weights⟩ := mask_certificate m core
  have fits : portsFit q (capacity m) := by
    intro i
    have ri := rooms i
    have di := degrees i.val (List.mem_range.mpr (by omega))
    omega
  obtain ⟨smallerAll, smallerSignal⟩ := antitone_certificate q (capacity m) fits
  obtain ⟨innerSignal, innerAll⟩ := weights role
  have boundSignal := Nat.le_trans innerSignal (smallerSignal role)
  have boundAll := Nat.le_trans innerAll smallerAll
  obtain ⟨pSignal, pAll⟩ := port_certificate role q legal
  change 2*inside role m true + outside role q true + signals ⟨role,0,q⟩ ≤ signalBudget role ∧
    2*inside role m true + outside role q true + signals ⟨role,0,q⟩ +
      (2*inside role m false + outside role q false + rails ⟨role,0,q⟩) ≤
        signalBudget role + railBudget role
  omega

/-- Nonnegative linear interpolation of the endpoint comparisons, with
multipliers D−R and R. The statement includes zero prices. -/
theorem interpolate (R D s r S T : Nat) (price : R ≤ D)
    (zeroRail : s ≤ S) (equalPrice : s+r ≤ S+T) :
    D*s + R*r ≤ D*S + R*T := by
  have low := Nat.mul_le_mul_left (D-R) zeroRail
  have high := Nat.mul_le_mul_left R equalPrice
  rw [Nat.mul_add, Nat.mul_add] at high
  have expansion (x : Nat) : D*x = (D-R)*x + R*x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel price]
  rw [expansion s, expansion S]
  omega

/-- The tie rule minimizes the actual weighted discrepancy for every rail
price in the interval, including the degenerate case of zero-price rails. -/
theorem nearest_profile (R D : Nat) (price : R ≤ D) (o : Observation) (other : Bool) :
    D*signals o + R*rails o ≤ D*errors o other true + R*errors o other false := by
  have endpoints : ∀ (contact : Bool) (digits : Fin 81) (alt : Bool),
      let obj := Observation.mk contact 0 digits
      signals obj ≤ errors obj alt true ∧
      signals obj + rails obj ≤ errors obj alt true + errors obj alt false := by decide
  have h := endpoints o.contact o.digits other
  exact interpolate R D _ _ _ _ price h.1 h.2

theorem local_account (R D : Nat) (price : R ≤ D) (o : Observation)
    (valid : feasible o = true) :
    score R D o + R*rails o + D*signals o ≤ budget R D o.contact := by
  obtain ⟨low, high⟩ := local_endpoints o.contact o.mask o.digits valid
  have mix := interpolate R D (coefficient o true + signals o) (coefficient o false + rails o)
    (signalBudget o.contact) (railBudget o.contact) price low high
  rw [Nat.mul_add, Nat.mul_add] at mix
  unfold score budget
  omega

def numberFeasible (contact : Bool) : Nat := Id.run do
  let mut total := 0
  for m in List.range 512 do
    for q in List.range 81 do
      if feasible ⟨contact,⟨m%512,Nat.mod_lt _ (by decide)⟩,⟨q%81,Nat.mod_lt _ (by decide)⟩⟩ then
        total := total + 1
  return total

theorem feasible_counts : numberFeasible true = 5304 ∧ numberFeasible false = 3968 := by
  native_decide

def topPath : List Nat := [0,6,2,5,4,3,7,1]
def bottomPath : List Nat := [2,6,0,4,5,1,7,3]

def honest (contact top : Bool) : Observation :=
  ⟨contact, if top then 506 else 431, if top then 4 else 36⟩

def pathEdges (p : List Nat) : List Edge :=
  (p.zip (p.drop 1)).map fun (a,b) => (min a b, max a b)

def pathCheck (contact top : Bool) : Bool :=
  let o := honest contact top
  let p := if top then topPath else bottomPath
  let f := internalEdges o
  p.length == 8 && (List.range 8).all p.contains && follows p &&
    (pathEdges p).length == f.length && (pathEdges p).all f.contains &&
    (List.range 8).all (fun i => degree f i + socket o.digits.val i == 2) &&
    (List.range 4).all (fun i => socket o.digits.val i == predicted top i) &&
    feasible o && chooseTop o == top

theorem honest_paths : ∀ (contact top : Bool), pathCheck contact top = true := by decide

theorem honest_coefficients : ∀ (contact top : Bool),
    let o := honest contact top
    coefficient o true = signalBudget contact ∧ coefficient o false = railBudget contact ∧
    signals o = 0 ∧ rails o = 0 := by decide

theorem honest_scores (R D : Nat) (contact top : Bool) :
    score R D (honest contact top) = budget R D contact := by
  obtain ⟨sig, rail, _⟩ := honest_coefficients contact top
  unfold score budget
  rw [sig, rail]

theorem sum_accounts (R D : Nat) (price : R ≤ D) (os : List Observation)
    (valid : ∀ o ∈ os, feasible o = true) :
    (os.map (score R D)).sum + R*(os.map rails).sum + D*(os.map signals).sum ≤
      (os.map (fun o => budget R D o.contact)).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    have h := local_account R D price o (valid o (by simp))
    have rest := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- The incidence bounds connect the finite devices to a tour's wiring.
Every violated parity charges a signal discrepancy. Every disagreeing rail
charges a rail discrepancy. The observed list may have arbitrary size. -/
theorem physical_budget (R D : Nat) (price : R ≤ D) (os : List Observation)
    (u j lostScaled : Nat) (valid : ∀ o ∈ os, feasible o = true)
    (hubCharge : u ≤ (os.map signals).sum) (railCharge : j ≤ (os.map rails).sum)
    (loss : (os.map (score R D)).sum + lostScaled =
      (os.map (fun o => budget R D o.contact)).sum) :
    D*u + R*j ≤ lostScaled := by
  have total := sum_accounts R D price os valid
  have hub := Nat.mul_le_mul_left D hubCharge
  have rail := Nat.mul_le_mul_left R railCharge
  omega

end UniformWeightedSelector
