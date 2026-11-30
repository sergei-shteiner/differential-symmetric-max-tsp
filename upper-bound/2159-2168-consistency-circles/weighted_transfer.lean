import vector_decoder
import parity_graph

/-! Transfer for a circle with cut factor (d+b)/d, where d=a+b.  The
probabilistic construction of a circle with that cut factor, the signed PCP,
and the existence of the lifted YES tour are external to this file. -/
namespace WeightedParityTransfer
open HybridRounding

/-- Integer form of weighted terminal expansion. -/
def ExpandsAt (num den : Nat) (w : Wheel V) : Prop := ∀ f : V → Bool,
  num * min (changedTo w f true) (changedTo w f false) ≤ den * disagreements w f

private theorem repair (f : V → Bool) (w : Wheel V) (h : ExpandsAt num den w) :
    num * changedTo w f (majority w f) ≤ den * disagreements w f := by
  by_cases ht : changedTo w f true ≤ changedTo w f false
  · simpa [majority, ht, Nat.min_eq_left ht] using h f
  · simpa [majority, ht, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge ht))] using h f

theorem weighted_changes (num den : Nat) (f after : V → Bool) (ws : List (Wheel V))
    (agree : ∀ w ∈ ws, ∀ v ∈ w.contacts, after v = majority w f)
    (expand : ∀ w ∈ ws, ExpandsAt num den w) :
    num * count (fun v => bitCost (f v) (after v)) (ws.flatMap Wheel.contacts) ≤
      den * count (fun w => disagreements w f) ws := by
  induction ws with
  | nil => simp [count]
  | cons w ws ih =>
    have hw := repair f w (expand w (by simp))
    have same : count (fun x => bitCost (f x) (after x)) w.contacts =
        changedTo w f (majority w f) := by
      unfold count changedTo
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [agree w (by simp) x hx]
    have tail := ih (fun t ht => agree t (List.mem_cons_of_mem _ ht))
                    (fun t ht => expand t (List.mem_cons_of_mem _ ht))
    rw [List.flatMap_cons, count_append, same]
    change _ ≤ den * (disagreements w f + count (fun w => disagreements w f) ws)
    simpa only [Nat.mul_add] using Nat.add_le_add hw tail

/-- Pins use disjoint contacts and all hubs use each contact twice. Both
counts are for one common majority assignment, chosen before the pins. -/
theorem interpolate (a b u changes pins odd rail lost : Nat)
    (h₁ : pins ≤ u + changes) (h₂ : odd ≤ u + 2 * changes)
    (ex : (a+2*b)*changes ≤ (a+b)*rail) (tour : u+rail ≤ 2*lost) :
    a*pins+b*odd ≤ (a+b)*(2*lost) := by
  calc
    a*pins+b*odd ≤ a*(u+changes)+b*(u+2*changes) :=
      Nat.add_le_add (Nat.mul_le_mul_left a h₁) (Nat.mul_le_mul_left b h₂)
    _ = (a+b)*u+(a+2*b)*changes := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      rw [Nat.mul_left_comm b 2 changes]
      omega
    _ ≤ (a+b)*u+(a+b)*rail := Nat.add_le_add_left ex _
    _ = (a+b)*(u+rail) := (Nat.mul_add _ _ _).symm
    _ ≤ (a+b)*(2*lost) := Nat.mul_le_mul_left _ tour

theorem majority_for_all_pins (a b : Nat) (localBits : V → Bool) (variables : List X)
    (owner : V → X) (wheel : X → Wheel V) (hubs : List (Clause V)) (lost : Nat)
    (tag : ∀ x ∈ variables, ∀ v ∈ (wheel x).contacts, owner v = x)
    (expand : ∀ x ∈ variables, ExpandsAt (a+2*b) (a+b) (wheel x))
    (twice : let contacts := (variables.map wheel).flatMap Wheel.contacts
      (hubs.flatMap occurrences).Perm (contacts ++ contacts))
    (portBudget : count (unsat localBits) hubs +
       count (fun w => disagreements w localBits) (variables.map wheel) ≤ 2*lost) :
    ∃ assignment : X → Bool, ∀ (pins spareHubs : List (Clause V)) (spareInputs : List V),
      (pins ++ spareHubs).Perm hubs →
      ((pins.flatMap occurrences) ++ spareInputs).Perm
        ((variables.map wheel).flatMap Wheel.contacts) →
      a * count (unsat assignment) (pins.map (rename owner)) +
      b * count (unsat assignment) (hubs.map (rename owner)) ≤ (a+b)*(2*lost) := by
  let assignment := fun x => majority (wheel x) localBits
  refine ⟨assignment, ?_⟩
  intro pins spareHubs spareInputs hubList inputList
  let discrepancy := fun x => bitCost (localBits x) ((assignment ∘ owner) x)
  have ex := weighted_changes (a+2*b) (a+b) localBits (assignment ∘ owner)
    (variables.map wheel) (by
      intro w hw v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      change majority (wheel (owner v)) localBits = _
      rw [tag x hx v hv]) (by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact expand x hx)
  have p := clause_changes localBits (assignment ∘ owner) pins
  have o := clause_changes localBits (assignment ∘ owner) hubs
  have subP := count_perm (unsat localBits) hubList
  have subI := count_perm discrepancy inputList
  have dup := count_perm discrepancy twice
  rw [count_append] at subP subI dup
  rw [evaluation, evaluation]
  apply interpolate a b (count (unsat localBits) hubs)
    (count discrepancy ((variables.map wheel).flatMap Wheel.contacts)) _ _ _ _ _ _ ex portBudget
  · change count (unsat (assignment ∘ owner)) pins ≤ count (unsat localBits) hubs + _
    change count (unsat (assignment ∘ owner)) pins ≤ count (unsat localBits) pins +
      count discrepancy (pins.flatMap occurrences) at p
    omega
  · change count (unsat (assignment ∘ owner)) hubs ≤ count (unsat localBits) hubs + _
    change count (unsat (assignment ∘ owner)) hubs ≤ count (unsat localBits) hubs +
      count discrepancy (hubs.flatMap occurrences) at o
    omega

/-- The actual 45-edge table, counting both statistics in the same word.
There are 16 equally frequent words in each of the 2048 syndrome fibres. -/
def uniformMoments : Nat × Nat := Id.run do
  let table := ParityGraph.table
  let mut pinTotal := 0
  let mut oddTotal := 0
  for w in [0:32768] do
    let s := ParityGraph.oddSet w
    let p := table.getD s 0
    pinTotal := pinTotal + ParityGraph.sizes[p &&& ParityGraph.full]! + ParityGraph.sizes[p >>> 15]!
    oddTotal := oddTotal + ParityGraph.sizes[s &&& ParityGraph.full]! + ParityGraph.sizes[s >>> 15]!
  return (pinTotal, oddTotal)

theorem uniform_moments : uniformMoments = (312144,491520) := by native_decide

theorem weighted_mean (a b : Nat) :
    a * uniformMoments.1 + b * uniformMoments.2 =
       16*(19509*(a+b)+11211*b) := by
  rw [uniform_moments]
  simp only [Nat.mul_add]
  omega

private theorem distribute_scale (s x a : Nat) : s*(a*x) = a*(s*x) := by
  rw [← Nat.mul_assoc, Nat.mul_comm s a, Nat.mul_assoc]

/-- Combine the two NO moment estimates for the same decoded assignment.
Integer deviations for the two functions can be supplied separately. -/
theorem combine_source (a b m p o ep eo : Nat)
    (hp : 19509*m ≤ 2048*p+ep) (ho : 30720*m ≤ 2048*o+eo) :
    (19509*(a+b)+11211*b)*m ≤ 2048*(a*p+b*o)+(a*ep+b*eo) := by
  have joint := Nat.add_le_add (Nat.mul_le_mul_left a hp) (Nat.mul_le_mul_left b ho)
  rw [Nat.mul_add a, Nat.mul_add b, distribute_scale a m, distribute_scale b m,
    distribute_scale a p, distribute_scale b o] at joint
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_add 2048,
    Nat.mul_assoc 19509 a, Nat.mul_assoc 19509 b, Nat.mul_assoc 11211 b]
  omega

/-- A pullback with the same sheet count for both base statistics. -/
theorem lift_score (a b sheets pins odd lost : Nat)
    (budget : a*(sheets*pins) + b*(sheets*odd) ≤ (a+b)*(2*lost)) :
    sheets*(a*pins+b*odd) ≤ (a+b)*(2*lost) := by
  simpa only [Nat.mul_add, distribute_scale sheets pins, distribute_scale sheets odd] using budget

/-- Source deviation is allowed in the units of the weighted source moment.
The lower bound on lost edges works for any period or graph size. -/
theorem no_loss (d b sheets blocks score error lost : Nat)
    (source : (19509*d+11211*b)*blocks ≤ 2048*score+error)
    (decode : sheets*score ≤ d*(2*lost)) :
    (19509*d+11211*b)*(sheets*blocks) ≤ (4096*d)*lost+sheets*error := by
  have scaled := Nat.mul_le_mul_left sheets source
  rw [Nat.mul_add, distribute_scale sheets blocks, distribute_scale sheets score] at scaled
  have comp := Nat.add_le_add_right (Nat.mul_le_mul_left 2048 decode) (sheets*error)
  apply Nat.le_trans scaled
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using comp

/-- General cross-multiplied NO bound. The city budget is cNum/cDen per
block per sheet, and the cut factor is (d+b)/d. -/
theorem no_reward (cNum cDen d b sheets blocks score error reward lost : Nat)
    (source : (19509*d+11211*b)*blocks ≤ 2048*score+error)
    (decode : sheets*score ≤ d*(2*lost))
    (cities : cDen*(reward+lost) = cNum*(sheets*blocks)) :
    cDen*((19509*d+11211*b)*(sheets*blocks)) + (4096*d)*(cDen*reward) ≤
      (4096*d)*(cNum*(sheets*blocks)) + cDen*(sheets*error) := by
  have l := Nat.mul_le_mul_left cDen (no_loss d b sheets blocks score error lost source decode)
  rw [Nat.mul_add, distribute_scale cDen lost] at l
  rw [← cities, Nat.mul_add cDen, Nat.mul_add (4096*d)]
  omega

/-- A solver of ratio p/q separates the YES and NO outputs whenever its fixed
strict margin exceeds the two finite error terms. -/
theorem strict_separation (p q dn nn N yesError noError output : Nat)
    (yes : p*N ≤ q*output + p*yesError)
    (margin : q*(nn*N) + q*noError + dn*(p*yesError) < dn*(p*N)) :
    nn*N+noError < dn*output := by
  apply Nat.lt_of_not_ge
  intro fail
  have bad := Nat.mul_le_mul_left q fail
  rw [Nat.mul_add] at bad
  have ok := Nat.mul_le_mul_left dn yes
  rw [Nat.mul_add, distribute_scale dn output] at ok
  omega

/-- Clearing a fixed rational strict margin leaves at least one full unit
per unit of reference size N, so sublinear source errors are sufficient. -/
theorem margin_from_ratio (p q dn nn N yesError noError : Nat)
    (strict : q*nn < dn*p) (noise : q*noError+dn*(p*yesError) < N) :
    q*(nn*N)+q*noError+dn*(p*yesError) < dn*(p*N) := by
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt strict)
  rw [Nat.succ_mul, Nat.mul_assoc, Nat.mul_assoc] at h
  omega

/-- For mean checker gap 35/8 there are 35/16 checker devices per contact,
45 contacts per block and eight cities per device. -/
theorem period_budget : 2*45*8*(16+35) = 2295*16 := by decide

/-- Chosen cut factor 1 + 247/1012727 and the strict threshold 2159/2168. -/
theorem period35_no (sheets blocks score error reward lost : Nat)
    (source : 19760060160 * blocks ≤ 2048*score+error)
    (decode : sheets*score ≤ 1012727*(2*lost))
    (cities : 2*(reward+lost) = 2295*(sheets*blocks)) :
    2074064896*(2*reward) ≤ 4740218876160*(sheets*blocks)+sheets*error := by
  have bound := no_loss 1012727 247 sheets blocks score error lost (by simpa using source) decode
  omega

/-- Compose physical cycle-port accounting, weighted majority rounding and
finite NO separation. The source hypothesis is stated on the same lifted
hubs as the tour. For each global assignment its pins can be chosen later.
Here error is the whole lifted source deviation in moment units. -/
theorem period35_physical_no (observed localBits : V → Bool)
    (variables : List X) (owner : V → X) (wheel : X → Wheel V)
    (rails : List (V × V)) (hubs : List (Clause V)) (devicePorts : List (List V))
    (units error reward lost : Nat)
    (tag : ∀ x ∈ variables, ∀ v ∈ (wheel x).contacts, owner v = x)
    (expand : ∀ x ∈ variables, ExpandsAt 1012974 1012727 (wheel x))
    (twice : let contacts := (variables.map wheel).flatMap Wheel.contacts
      (hubs.flatMap occurrences).Perm (contacts ++ contacts))
    (same : ∀ e ∈ rails, observed e.1 = observed e.2)
    (observedParity : count (unsat observed) hubs = 0)
    (wiring : ((rails.flatMap VectorDecoder.ends) ++ (hubs.flatMap occurrences)).Perm
        devicePorts.flatten)
    (railOwnership : count (fun e => bitCost (localBits e.1) (localBits e.2)) rails =
        count (fun w => disagreements w localBits) (variables.map wheel))
    (portBudget : count (count (fun v => bitCost (observed v) (localBits v))) devicePorts
        ≤ 2*lost)
    (source : ∀ assignment : X → Bool, ∃ (pins unused : List (Clause V)) (spare : List V),
        (pins ++ unused).Perm hubs ∧
        ((pins.flatMap occurrences) ++ spare).Perm
          ((variables.map wheel).flatMap Wheel.contacts) ∧
        19760060160*units ≤ 2048*(1012480 * count (unsat assignment) (pins.map (rename owner)) +
          247 * count (unsat assignment) (hubs.map (rename owner))) + error)
    (cities : 2*(reward+lost) = 2295*units) :
    2074064896*(2*reward) ≤ 4740218876160*units+error := by
  have physical := VectorDecoder.physical_charges observed localBits rails hubs devicePorts
    lost same observedParity wiring portBudget
  rw [railOwnership] at physical
  obtain ⟨assignment, allPins⟩ := majority_for_all_pins 1012480 247 localBits variables owner
    wheel hubs lost tag expand twice physical
  obtain ⟨pins, unused, spare, hubList, portList, sourceBound⟩ := source assignment
  have decoder := allPins pins unused spare hubList portList
  have bound := period35_no 1 units _ error reward lost sourceBound (by simpa using decoder)
    (by simpa using cities)
  simpa using bound

theorem period35_ratio :
    1012480+247 = 1012727 ∧ 1012480+2*247 = 1012974 ∧
    (19509*1012727+11211*247 : Nat) = 19760060160 ∧
    4740218876160 = 2159*2195562240 ∧
    (2074064896*2295 : Nat) = 2168*2195562240 ∧
    2159*1572864 < 1566361*2168 ∧ 99*2168 < 100*2159 := by decide

end WeightedParityTransfer
