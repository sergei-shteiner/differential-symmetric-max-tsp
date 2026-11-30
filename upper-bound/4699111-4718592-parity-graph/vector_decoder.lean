import HybridRounding

namespace VectorDecoder
open HybridRounding

def ends (e : P × P) : List P := [e.1, e.2]

private theorem triangle_error : ∀ a b c : Bool,
    bitCost a b ≤ bitCost c a + bitCost c b := by decide

private theorem rail_charges (observed predicted : P → Bool) (rails : List (P × P))
    (same : ∀ e ∈ rails, observed e.1 = observed e.2) :
    count (fun e => bitCost (predicted e.1) (predicted e.2)) rails ≤
      count (fun p => bitCost (observed p) (predicted p)) (rails.flatMap ends) := by
  induction rails with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have h := triangle_error (predicted e.1) (predicted e.2) (observed e.1)
    have tail := ih (fun e he => same e (by simp [he]))
    have he := same e (by simp)
    rw [List.flatMap_cons, count_append]
    simp only [ends, count, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero] at tail ⊢
    rw [← he]
    omega

/-- Physical port accounting. Each port is counted once, even though
    both ends of every lifted input edge enter different checks. -/
theorem physical_charges (observed predicted : P → Bool) (rails : List (P × P))
    (hubs : List (Clause P)) (devicePorts : List (List P)) (lost : Nat)
    (same : ∀ e ∈ rails, observed e.1 = observed e.2)
    (observedParity : count (unsat observed) hubs = 0)
    (wiring : ((rails.flatMap ends) ++ (hubs.flatMap occurrences)).Perm devicePorts.flatten)
    (budgets : count (count (fun p => bitCost (observed p) (predicted p))) devicePorts
        ≤ 2 * lost) :
    count (unsat predicted) hubs +
    count (fun e => bitCost (predicted e.1) (predicted e.2)) rails ≤ 2 * lost := by
  have c := clause_changes observed predicted hubs
  have e := rail_charges observed predicted rails same
  have partition := count_perm (fun p => bitCost (observed p) (predicted p)) wiring
  rw [count_append, count_flat] at partition
  omega

/-- One source assignment works simultaneously for every choice of pinned
    hubs with disjoint input contacts. Lists of unused hubs and contacts
    certify the two inclusions with multiplicity. Source signs are absorbed
    in each ternary clause's right-hand side after gauging the circles. -/
theorem majority_for_all_pins (localBits : V → Bool) (variables : List X)
    (owner : V → X) (wheel : X → Wheel V) (hubs : List (Clause V)) (lost : Nat)
    (tag : ∀ x ∈ variables, ∀ v ∈ (wheel x).contacts, owner v = x)
    (expand : ∀ x ∈ variables, Expands (wheel x))
    (portBudget : count (unsat localBits) hubs +
      count (fun w => disagreements w localBits) (variables.map wheel) ≤ 2 * lost) :
    ∃ a : X → Bool, ∀ (pins spareHubs : List (Clause V)) (spareInputs : List V),
      (pins ++ spareHubs).Perm hubs →
      ((pins.flatMap occurrences) ++ spareInputs).Perm
        ((variables.map wheel).flatMap Wheel.contacts) →
      count (unsat a) (pins.map (rename owner)) ≤ 2 * lost := by
  let a := fun x => majority (wheel x) localBits
  refine ⟨a, ?_⟩
  intro pins spareHubs spareInputs hubList inputList
  have changes := majority_contact_changes localBits (a ∘ owner) (variables.map wheel) (by
    intro w hw v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    change majority (wheel (owner v)) localBits = _
    rw [tag x hx v hv]) (by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact expand x hx)
  have localSum := count_perm (unsat localBits) hubList
  have inputSum := count_perm (fun p => bitCost (localBits p) ((a ∘ owner) p)) inputList
  rw [count_append] at localSum inputSum
  have charge := clause_changes localBits (a ∘ owner) pins
  rw [evaluation]
  omega

end VectorDecoder
