import weighted_transfer
import weighted_selector

/-! Rail price r=den/num is reciprocal to cut factor num/den. Scores are
integers in units of 1/num. The concrete decoder below uses the exhaustive
weighted selector certificate and records its incidence assumptions. -/
namespace TernaryRailTransfer
open HybridRounding WeightedParityTransfer

theorem pin_budget (num den pins u changes rail lostScaled : Nat)
    (pin : pins ≤ u+changes) (expands : num*changes ≤ den*rail)
    (physical : num*u+den*rail ≤ lostScaled) : num*pins ≤ lostScaled := by
  have h := Nat.mul_le_mul_left num pin
  rw [Nat.mul_add] at h
  exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add_left expands _) physical)

/-- A single source majority assignment works for all disjoint pin choices,
even when the pin set is chosen after the assignment. -/
theorem majority_weighted_pins (num den : Nat) (localBits : V → Bool) (variables : List X)
    (owner : V → X) (wheel : X → Wheel V) (hubs : List (Clause V)) (lostScaled : Nat)
    (tag : ∀ x ∈ variables, ∀ v ∈ (wheel x).contacts, owner v = x)
    (expand : ∀ x ∈ variables, ExpandsAt num den (wheel x))
    (physical : num * count (unsat localBits) hubs +
      den * count (fun w => disagreements w localBits) (variables.map wheel) ≤ lostScaled) :
    ∃ assignment : X → Bool, ∀ (pins unused : List (Clause V)) (spare : List V),
      (pins ++ unused).Perm hubs → ((pins.flatMap occurrences) ++ spare).Perm
        ((variables.map wheel).flatMap Wheel.contacts) →
      num * count (unsat assignment) (pins.map (rename owner)) ≤ lostScaled := by
  let assignment := fun x => majority (wheel x) localBits
  refine ⟨assignment, ?_⟩
  intro pins unused spare H I
  let diff := fun v => bitCost (localBits v) ((assignment ∘ owner) v)
  have w := weighted_changes num den localBits (assignment ∘ owner) (variables.map wheel)
    (by
      intro group hg v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      change majority (wheel (owner v)) localBits = _
      rw [tag x hx v hv])
    (by
      intro group hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
      exact expand x hx)
  apply pin_budget num den _ (count (unsat localBits) hubs)
    (count diff ((variables.map wheel).flatMap Wheel.contacts)) _ _ _ w physical
  have relative := clause_changes localBits (assignment ∘ owner) pins
  have subP := count_perm (unsat localBits) H
  have subI := count_perm diff I
  rw [count_append] at subP subI
  rw [evaluation]
  change count (unsat (assignment ∘ owner)) pins ≤ count (unsat localBits) pins +
    count diff (pins.flatMap occurrences) at relative
  omega

/-- From the actual list of feasible weighted selector observations to one
source assignment, before the disjoint pinned hubs are chosen. The two
incidence bounds express the wiring: each locally odd hub charges a signal
error, and each disagreeing circle edge charges a rail error. The deficit
identity counts every internal edge once and both incident halves of an
external edge. -/
theorem physical_majority_for_all_pins
    (devices : List WeightedSelector.Observation) (localBits : V → Bool)
    (variables : List X) (owner : V → X) (wheel : X → Wheel V)
    (hubs : List (Clause V)) (lostScaled : Nat)
    (feasible : ∀ o ∈ devices, WeightedSelector.feasible o = true)
    (signalIncidences : count (unsat localBits) hubs ≤
       (devices.map WeightedSelector.signals).sum)
    (railIncidences : count (fun w => disagreements w localBits) (variables.map wheel) ≤
       (devices.map WeightedSelector.rails).sum)
    (deficit : (devices.map WeightedSelector.score).sum + lostScaled =
       (devices.map (fun o => WeightedSelector.budget o.contact)).sum)
    (ownerAgrees : ∀ x ∈ variables, ∀ v ∈ (wheel x).contacts, owner v = x)
    (expansion : ∀ x ∈ variables,
       ExpandsAt WeightedSelector.D WeightedSelector.R (wheel x)) :
    ∃ assignment : X → Bool, ∀ (pins unused : List (Clause V)) (spare : List V),
      (pins ++ unused).Perm hubs → ((pins.flatMap occurrences) ++ spare).Perm
        ((variables.map wheel).flatMap Wheel.contacts) →
      WeightedSelector.D * count (unsat assignment) (pins.map (rename owner)) ≤ lostScaled := by
  have paid := WeightedSelector.physical_budget devices
    (count (unsat localBits) hubs)
    (count (fun w => disagreements w localBits) (variables.map wheel))
    lostScaled feasible signalIncidences railIncidences deficit
  exact majority_weighted_pins WeightedSelector.D WeightedSelector.R localBits variables
    owner wheel hubs lostScaled ownerAgrees expansion paid

/-- Source error is in the 2048-denominator pin score units. Scaled rewards
and deficits are measured in units of 1/1012974. -/
theorem period35_no (sheets blocks pins error rewardScaled lostScaled : Nat)
    (source : 19509*blocks ≤ 2048*pins+error)
    (tour : 1012974*(sheets*pins) ≤ lostScaled)
    (budget : rewardScaled+lostScaled=2324341845*(sheets*blocks)) :
    2048*rewardScaled ≤ 4740489988794*(sheets*blocks)+1012974*(sheets*error) := by
  have h := Nat.mul_le_mul_left sheets source
  have scale (x y : Nat) : sheets*(x*y)=x*(sheets*y) := by
    rw [← Nat.mul_assoc, Nat.mul_comm sheets x, Nat.mul_assoc]
  rw [Nat.mul_add, scale, scale] at h
  have s := Nat.mul_le_mul_left 1012974 h
  rw [Nat.mul_add] at s
  omega

theorem exact_ceiling :
    (45*(12*1012974+39*1012727) : Nat) = 2324341845 ∧
    1012974*19509 = 19762109766 ∧
    2048*2324341845 = 126*37779778560 ∧
    2048*2324341845-19762109766 = 126*37622936419 ∧
    37622936419*2168 < 2159*37779778560 ∧
    99*37779778560 < 100*37622936419 := by decide

end TernaryRailTransfer
