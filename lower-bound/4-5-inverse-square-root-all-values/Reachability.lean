import Std

namespace WeightedReachability

/-- At each positive integral price threshold, count all elements at or above it. -/
def above : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, t => (if t ≤ x then 1 else 0) + above xs t

theorem above_pred (xs : List Nat) (t : Nat) :
    above (xs.map Nat.pred) (t+1) = above xs (t+2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, above, ih]
    cases x <;> simp [Nat.succ_le_succ_iff] <;> omega

theorem sum_pred (xs : List Nat) :
    xs.sum = (xs.map Nat.pred).sum + above xs 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, above]
    cases x <;> simp <;> omega

/-- Integrating the endpoint count over price levels. Rational prices are
    reduced to integral units by clearing their finite list of denominators. -/
theorem sum_of_tails (cap : Nat) (slots stars : List Nat) (d : Nat)
    (bound : ∀ x ∈ slots, x ≤ cap)
    (tail : ∀ t, d * above slots (t+1) ≤ 4 * above stars (t+1)) :
    d * slots.sum ≤ 4 * stars.sum := by
  induction cap generalizing slots stars with
  | zero =>
    have zeroes : ∀ (xs : List Nat), (∀ x ∈ xs, x ≤ 0) → xs.sum = 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro h
        have h₁ := h x (by simp)
        have h₂ := ih (fun y hy => h y (by simp [hy]))
        simp [show x = 0 by omega, h₂]
    simp [zeroes slots bound]
  | succ cap ih =>
    have smaller : ∀ y ∈ slots.map Nat.pred, y ≤ cap := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Nat.pred_le_pred (bound x hx)
    have next := ih (slots.map Nat.pred) (stars.map Nat.pred) smaller
      (fun t => by simpa only [above_pred] using tail (t+1))
    have top : d * above slots 1 ≤ 4 * above stars 1 := tail 0
    rw [sum_pred slots, sum_pred stars, Nat.mul_add, Nat.mul_add]
    omega

/-- The two weighted double-counting inequalities force a nonempty
    collection of B₁ vertices with mean mass from C strictly above d/2.
    All internal and cross masses have been multiplied by a common scale. -/
theorem boundary_average (d scale free boundary side cross internal : Nat)
    (positive : 0 < d * scale * free)
    (small_internal : 4*internal + d*scale*free ≤ d*scale*side)
    (cut : d*scale*boundary + d*scale*side ≤ 2*cross + 4*internal) :
    d*scale*boundary < 2*cross := by omega

/-- If the suffix starting with the first choice above threshold has L slots,
    its size is bounded by the high vertices; the earlier slots have zero
    contribution at this threshold. Listings count the two slots of a singleton. -/
theorem suffix_budget (d highSlots free reachable highVertices : Nat)
    (remaining : highSlots ≤ free) (rotation : d*free ≤ 4*reachable)
    (cheapest : reachable ≤ highVertices) : d*highSlots ≤ 4*highVertices := by
  have := Nat.mul_le_mul_left d remaining
  omega

/-- The second entry of each row is the drop to the next weighted maximum
    degree (from D_i to D_{i+1}, with final degree zero). -/
def firstDegree (rows : List (Nat × Nat)) : Nat := (rows.map Prod.snd).sum

def degreeSum : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rs => firstDegree (r :: rs) + degreeSum rs

def removedMass : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rs => r.1 * firstDegree (r :: rs) + removedMass rs

/-- Credit is the unused part of the bound i*d on four times the removal
    count up to the current prefix. -/
def prefixBudget (d credit : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | r :: rs => 4*r.1 ≤ d+credit ∧ prefixBudget d (d+credit-4*r.1) rs

/-- Summation by parts for the nested sets of reachable endpoints. -/
theorem prefix_mass (rows : List (Nat × Nat)) (d credit : Nat)
    (prefixes : prefixBudget d credit rows) :
    4*removedMass rows ≤ d*degreeSum rows + credit*firstDegree rows := by
  induction rows generalizing credit with
  | nil => simp [removedMass, degreeSum, firstDegree]
  | cons r rs ih =>
    obtain ⟨step, tail⟩ := prefixes
    have recurse := ih _ tail
    let spare := d+credit-4*r.1
    have balance : 4*r.1+spare = d+credit := by dsimp [spare]; omega
    let z := firstDegree (r::rs)
    have monotone : firstDegree rs ≤ z := by
      unfold z firstDegree
      simp
    have spare_le := Nat.mul_le_mul_left spare monotone
    have pay := congrArg (fun x : Nat => x*z) balance
    simp only [Nat.add_mul, Nat.mul_assoc] at pay
    change 4*(r.1*z + removedMass rs) ≤ d*(z+degreeSum rs) + credit*z
    change 4*removedMass rs ≤ d*degreeSum rs + spare*firstDegree rs at recurse
    simp only [Nat.mul_add, Nat.mul_assoc]
    omega

/-- A prefix can freeze several endpoints at once, or the boundary argument
    can freeze one. Positive progress in either case proves the global
    reachable-set inequality by induction on the free multiplicity. -/
theorem freeze_induction {State : Type} (free reach : State → Nat) (d : Nat)
    (progress : ∀ s, 0 < free s → ∃ t k, 0 < k ∧ free t + k = free s ∧
      4*reach t+d*k ≤ 4*reach s) (s : State) :
    d*free s ≤ 4*reach s := by
  suffices claim : ∀ n (s : State), free s = n → d*free s ≤ 4*reach s from
    claim _ s rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x h
    by_cases zero : free x = 0
    · simp [zero]
    · obtain ⟨y,k,pos,dec,paid⟩ := progress x (by omega)
      have rec := ih (free y) (by omega) y rfl
      have total := congrArg (fun t => d*t) dec
      simp only [Nat.mul_add] at total
      omega

end WeightedReachability

#print axioms WeightedReachability.sum_of_tails
#print axioms WeightedReachability.boundary_average
#print axioms WeightedReachability.suffix_budget

#print axioms WeightedReachability.prefix_mass
#print axioms WeightedReachability.freeze_induction
