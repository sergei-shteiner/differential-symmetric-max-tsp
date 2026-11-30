import Std

/-! Semantic part of the MAX-E3-LIN-2 to Hybrid reduction.
A wheel stores its contact vertices and its equality edges. A clause uses
three occurrence copies. The partition hypothesis below is an actual
permutation of labelled occurrences, so no copy is counted twice. -/

namespace HybridRounding

def bitCost (x y : Bool) : Nat := if x = y then 0 else 1

structure Clause (V : Type) where
  x : V
  y : V
  z : V
  rhs : Bool

def unsat (v : V → Bool) (c : Clause V) : Nat :=
  bitCost ((v c.x ^^ v c.y) ^^ v c.z) c.rhs

def count (f : X → Nat) (xs : List X) : Nat := (xs.map f).sum

theorem count_append (f : X → Nat) (xs ys : List X) :
    count f (xs ++ ys) = count f xs + count f ys := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih => change f a + count f (xs ++ ys) = (f a + count f xs) + count f ys
                    rw [ih, Nat.add_assoc]

theorem count_flat (f : X → Nat) (groups : List (List X)) :
    count f groups.flatten = count (count f) groups := by
  induction groups with
  | nil => rfl
  | cons g gs ih => change count f (g ++ gs.flatten) = count f g + count (count f) gs
                    rw [count_append, ih]

theorem count_perm (f : X → Nat) {xs ys : List X} (h : xs.Perm ys) :
    count f xs = count f ys := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (f a + ·) ih
  | swap a b xs => change f b + (f a + count f xs) = f a + (f b + count f xs); omega
  | trans p q ih jh => exact ih.trans jh

private theorem boolean_parity :
    ∀ a b c d e f r : Bool, bitCost ((a ^^ b) ^^ c) r ≤
      bitCost ((d ^^ e) ^^ f) r + (bitCost d a + bitCost e b + bitCost f c) := by decide

def occurrences (c : Clause V) : List V := [c.x,c.y,c.z]

theorem clause_changes (before after : V → Bool) (clauses : List (Clause V)) :
    count (unsat after) clauses ≤ count (unsat before) clauses +
      count (fun x => bitCost (before x) (after x)) (clauses.flatMap occurrences) := by
  induction clauses with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    have h := boolean_parity (after c.x) (after c.y) (after c.z)
      (before c.x) (before c.y) (before c.z) c.rhs
    simp only [List.flatMap_cons, count_append] at *
    simp [count, occurrences, unsat] at ih ⊢
    simp at h
    omega

structure Wheel (V : Type) where
  contacts : List V
  edges : List (V × V)

def disagreements (w : Wheel V) (v : V → Bool) : Nat :=
  count (fun e => bitCost (v e.1) (v e.2)) w.edges

def changedTo (w : Wheel V) (v : V → Bool) (b : Bool) : Nat :=
  count (fun x => bitCost (v x) b) w.contacts

def majority (w : Wheel V) (v : V → Bool) : Bool :=
  decide (changedTo w v true ≤ changedTo w v false)

/-- Since XOR equalities are edges, the all-cuts condition is exactly the
inequality here, written for the characteristic function of the cut. -/
def Expands (w : Wheel V) : Prop := ∀ v : V → Bool,
  min (changedTo w v true) (changedTo w v false) ≤ disagreements w v

theorem repair (w : Wheel V) (v : V → Bool) (h : Expands w) :
    changedTo w v (majority w v) ≤ disagreements w v := by
  have bound := h v
  by_cases ht : changedTo w v true ≤ changedTo w v false
  · simpa [majority, ht, Nat.min_eq_left ht] using bound
  · simpa [majority, ht, Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge ht))] using bound

theorem majority_contact_changes (v after : V → Bool) (wheels : List (Wheel V))
    (agree : ∀ w ∈ wheels, ∀ x ∈ w.contacts, after x = majority w v)
    (expand : ∀ w ∈ wheels, Expands w) :
    count (fun x => bitCost (v x) (after x)) (wheels.flatMap Wheel.contacts) ≤
      count (fun w => disagreements w v) wheels := by
  induction wheels with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
    have part := repair w v (expand w (by simp))
    have eq : count (fun x => bitCost (v x) (after x)) w.contacts = changedTo w v (majority w v) := by
      unfold count changedTo
      congr 1
      apply List.map_congr_left
      intro x hx
      rw [agree w (by simp) x hx]
    have rest := ih (fun t ht => agree t (List.mem_cons_of_mem _ ht))
                    (fun t ht => expand t (List.mem_cons_of_mem _ ht))
    rw [List.flatMap_cons, count_append, eq]
    change _ ≤ disagreements w v + count (fun t => disagreements t v) ws
    omega

theorem majority_rounding (clauses : List (Clause V)) (wheels : List (Wheel V))
    (before after : V → Bool)
    (partition : (clauses.flatMap occurrences).Perm (wheels.flatMap Wheel.contacts))
    (after_majority : ∀ w ∈ wheels, ∀ x ∈ w.contacts, after x = majority w before)
    (expand : ∀ w ∈ wheels, Expands w) :
    count (unsat after) clauses ≤ count (unsat before) clauses +
      count (fun w => disagreements w before) wheels := by
  have h := clause_changes before after clauses
  rw [count_perm _ partition] at h
  have bound := majority_contact_changes before after wheels after_majority expand
  omega

def rename (owner : V → X) (c : Clause V) : Clause X :=
  ⟨owner c.x, owner c.y, owner c.z, c.rhs⟩

theorem evaluation (owner : V → X) (assign : X → Bool) (clauses : List (Clause V)) :
    count (unsat assign) (clauses.map (rename owner)) =
      count (unsat (assign ∘ owner)) clauses := by
  simp only [count, List.map_map]
  rfl

/-- Each copy belongs to the wheel of its owner; each contact occurs in a
unique ternary constraint by the occurrence-list permutation. Decoding an
arbitrary hybrid assignment yields a concrete source assignment and a bound
on all its violated parity equations. -/
theorem decode (clauses : List (Clause V)) (variables : List X)
    (owner : V → X) (w : X → Wheel V) (assignment : V → Bool)
    (tag : ∀ x ∈ variables, ∀ v ∈ (w x).contacts, owner v = x)
    (partition : (clauses.flatMap occurrences).Perm ((variables.map w).flatMap Wheel.contacts))
    (expand : ∀ x ∈ variables, Expands (w x)) :
    ∃ assignment' : X → Bool,
      count (unsat assignment') (clauses.map (rename owner)) ≤ count (unsat assignment) clauses +
        count (fun block => disagreements block assignment) (variables.map w) := by
  let decoded := fun x => majority (w x) assignment
  refine ⟨decoded, ?_⟩
  rw [evaluation]
  apply majority_rounding _ _ _ _ partition
  · intro block hb v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    change majority (w (owner v)) assignment = _
    rw [tag x hx v hv]
  · intro block hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact expand x hx

private theorem equalities_satisfied (w : Wheel V) (owner : V → X) (a : X → Bool)
    (same : ∀ e ∈ w.edges, owner e.1 = owner e.2) :
    disagreements w (a ∘ owner) = 0 := by
  unfold disagreements count
  have h : ∀ (edges : List (V × V)), (∀ e ∈ edges, owner e.1 = owner e.2) →
      (edges.map (fun e => bitCost (a (owner e.1)) (a (owner e.2)))).sum = 0 := by
    intro edges
    induction edges with
    | nil => simp
    | cons e es ih =>
      intro conform
      have he := conform e (by simp)
      change bitCost (a (owner e.1)) (a (owner e.2)) + _ = 0
      have hzero : bitCost (a (owner e.1)) (a (owner e.2)) = 0 := by simp [he, bitCost]
      rw [hzero, Nat.zero_add]
      exact ih (fun t ht => conform t (List.mem_cons_of_mem _ ht))
  exact h _ same

/-- Encoding is lossless because every equality connects copies of a single
variable. This direction does not depend on expansion. -/
theorem encode (clauses : List (Clause V)) (ws : List (Wheel V))
    (owner : V → X) (a : X → Bool)
    (same : ∀ w ∈ ws, ∀ e ∈ w.edges, owner e.1 = owner e.2) :
    count (unsat (a ∘ owner)) clauses + count (fun w => disagreements w (a ∘ owner)) ws =
      count (unsat a) (clauses.map (rename owner)) := by
  rw [evaluation]
  have h : count (fun w => disagreements w (a ∘ owner)) ws = 0 := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change disagreements w (a ∘ owner) + count _ ws = 0
      rw [equalities_satisfied _ _ _ (same w (by simp)), ih (fun v hv => same v (List.mem_cons_of_mem _ hv))]
  omega

end HybridRounding
