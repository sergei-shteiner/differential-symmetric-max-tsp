import transfer_split_medium

namespace PairedCircles
open HybridRounding IntermediateCircles

/-- Every contact appears in two actual occurrence positions. The signed
variables are expressed in the source gauge as in IntermediateCircles.decode. -/
theorem decode_pairs (clauses : List (Clause V)) (vars : List X)
    (owner : V → X) (w : X → Wheel V) (f : V → Bool)
    (tag : ∀ x ∈ vars, ∀ v ∈ (w x).contacts, owner v = x)
    (paired : (clauses.flatMap occurrences).Perm
      (((vars.map w).flatMap Wheel.contacts) ++ ((vars.map w).flatMap Wheel.contacts)))
    (expand : ∀ x ∈ vars, ExpandsAt599 (w x)) :
    ∃ a : X → Bool, 1000 * count (unsat a) (clauses.map (rename owner)) ≤
      1000 * count (unsat f) clauses +
      1198 * count (fun graph => disagreements graph f) (vars.map w) := by
  let a := fun x => majority (w x) f
  refine ⟨a, ?_⟩
  have estimates := clause_changes f (a ∘ owner) clauses
  rw [count_perm _ paired, count_append] at estimates
  have bound := IntermediateCircles.changes f (a ∘ owner) (vars.map w) (by
    intro b hb v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    change majority (w (owner v)) f = _
    rw [tag x hx v hv]) (by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact expand x hx)
  rw [evaluation]
  omega

/-- Every residue occurs on the step-two orbit, for any odd copy count. -/
theorem odd_orbit (k j : Nat) (hj : j < 2*k+1) :
    ∃ n : Nat, (2*n) % (2*k+1) = j := by
  by_cases he : j % 2 = 0
  · refine ⟨j/2, ?_⟩
    have h : 2*(j/2)=j := by omega
    rw [h, Nat.mod_eq_of_lt hj]
  · refine ⟨(j+(2*k+1))/2, ?_⟩
    have h : 2*((j+(2*k+1))/2) = j + (2*k+1) := by omega
    rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem no_binary_reward (m sourceLoss localFailures circleFailures score excess : Nat)
    (source : m ≤ 2*sourceLoss + 2*excess)
    (rounded : 1000*sourceLoss ≤ 1000*localFailures + 1198*circleFailures)
    (tour : 2*score + localFailures + circleFailures ≤ 120*m) :
    2396*score ≤ 143260*m + 1000*excess := by omega

theorem binary_ratio : 143260 * 7188 = (2396 * 60) * 7163 := by decide

end PairedCircles
