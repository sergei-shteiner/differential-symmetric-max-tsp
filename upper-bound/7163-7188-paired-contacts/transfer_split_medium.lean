import HybridRounding

namespace IntermediateCircles
open HybridRounding

def ExpandsAt599 (w : Wheel V) : Prop := ∀ f : V → Bool,
  1000 * min (changedTo w f true) (changedTo w f false) ≤ 599 * disagreements w f

private theorem repair (w : Wheel V) (f : V → Bool) (h : ExpandsAt599 w) :
    1000 * changedTo w f (majority w f) ≤ 599 * disagreements w f := by
  have bound := h f
  by_cases ht : changedTo w f true ≤ changedTo w f false
  · simpa [majority, ht, Nat.min_eq_left ht] using bound
  · simpa [majority, ht, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge ht))] using bound

theorem changes (f after : V → Bool) (ws : List (Wheel V))
    (agree : ∀ w ∈ ws, ∀ v ∈ w.contacts, after v = majority w f)
    (expand : ∀ w ∈ ws, ExpandsAt599 w) :
    1000 * count (fun v => bitCost (f v) (after v)) (ws.flatMap Wheel.contacts) ≤
    599 * count (fun w => disagreements w f) ws := by
  induction ws with
  | nil => simp [count]
  | cons w ws ih =>
    have hw := repair w f (expand w (by simp))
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
    change _ ≤ 599 * (disagreements w f + count (fun w => disagreements w f) ws)
    omega

/-- The clauses are written after flipping the negative circle back to the
original variable gauge. The right-hand side may vary across clauses. -/
theorem decode (clauses : List (Clause V)) (vars : List X)
    (owner : V → X) (w : X → Wheel V) (f : V → Bool)
    (tag : ∀ x ∈ vars, ∀ v ∈ (w x).contacts, owner v = x)
    (partition : (clauses.flatMap occurrences).Perm ((vars.map w).flatMap Wheel.contacts))
    (expand : ∀ x ∈ vars, ExpandsAt599 (w x)) :
    ∃ a : X → Bool, 1000 * count (unsat a) (clauses.map (rename owner)) ≤
      1000 * count (unsat f) clauses +
      599 * count (fun graph => disagreements graph f) (vars.map w) := by
  let a := fun x => majority (w x) f
  refine ⟨a, ?_⟩
  have estimates := clause_changes f (a ∘ owner) clauses
  rw [count_perm _ partition] at estimates
  have bound := changes f (a ∘ owner) (vars.map w) (by
    intro b hb v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    change majority (w (owner v)) f = _
    rw [tag x hx v hv]) (by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact expand x hx)
  rw [evaluation]
  omega

/-- Exact finite integer inequality for the NO reward. Here 2*excess is
the possible source deviation in the promise 2*sourceLoss + 2*excess ≥ m. -/
theorem no_reward (m sourceLoss localFailures circleFailures score excess : Nat)
    (source : m ≤ 2*sourceLoss + 2*excess)
    (rounded : 1000*sourceLoss ≤ 1000*localFailures + 599*circleFailures)
    (tour : 2*score + 2*localFailures + circleFailures ≤ 240*m) :
    1198*score ≤ 143260*m + 1000*excess := by omega

theorem ratio_identity : 143260 * 7188 = (1198 * 120) * 7163 := by decide

end IntermediateCircles
