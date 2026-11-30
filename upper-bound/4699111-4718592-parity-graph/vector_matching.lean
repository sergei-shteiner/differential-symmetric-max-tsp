import Std

namespace CyclePredicate

/-- A finite binary branch, with the possible parent outside the branch. -/
inductive Branch where
  | empty
  | node (left right : Branch)

def bit (b : Bool) : Nat := if b then 1 else 0

def free : Branch → Bool
  | .empty => false
  | .node l r => !(free l || free r)

/-- The optimum if the root cannot be matched to its parent. -/
def matching : Branch → Nat
  | .empty => 0
  | .node l r => matching l + matching r + bit (free l || free r)

/-- Maximum number of edges in the union of the two child branches. -/
def rootUnmatched : Branch → Nat
  | .empty => 0
  | .node l r => matching l + matching r

theorem free_iff_root_can_be_unmatched (l r : Branch) :
    free (.node l r) = true ↔
    matching (.node l r) = rootUnmatched (.node l r) := by
  cases hl : free l <;> cases hr : free r <;>
    simp [free, matching, rootUnmatched, bit, hl, hr]

/-- Optimum when the edge to the parent is available (both endpoints may skip it). -/
def offered (t : Branch) : Nat :=
  match t with
  | .empty => 0
  | .node _ _ => max (matching t) (1 + rootUnmatched t)

theorem offered_eq (t : Branch) : offered t = matching t + bit (free t) := by
  cases t with
  | empty => decide
  | node l r =>
    cases hl : free l <;> cases hr : free r <;>
      simp [offered, matching, rootUnmatched, free, bit, hl, hr] <;> omega

/-- At most one of the two child edges may be offered the parent's root. -/
theorem matching_recurrence (l r : Branch) :
    matching (.node l r) =
    max (offered l + matching r) (matching l + offered r) := by
  rw [offered_eq, offered_eq]
  cases hl : free l <;> cases hr : free r <;>
    simp [matching, bit, hl, hr] <;> omega

def vertices : Branch → Bool → Nat
  | .empty, _ => 0
  | .node l r, p =>
    bit (p || free l || free r) +
    vertices l (!(p || free r)) + vertices r (!(p || free l))

def reciprocal : Branch → Bool → Nat
  | .empty, _ => 0
  | .node l r, p =>
    bit ((!(p || free r)) && free l) + bit ((!(p || free l)) && free r) +
    reciprocal l (!(p || free r)) + reciprocal r (!(p || free l))

/-- Vertex indicators count the matching, reciprocal interior messages,
and one reciprocal message across the boundary when applicable. -/
theorem directed_count (t : Branch) (p : Bool) :
    vertices t p = matching t + reciprocal t p + bit (p && free t) := by
  induction t generalizing p with
  | empty => cases p <;> decide
  | node l r il ir =>
    simp only [vertices, matching, reciprocal, free]
    rw [il, ir]
    cases p <;> cases hl : free l <;> cases hr : free r <;>
      simp [bit, hl, hr] <;> omega

theorem forest_root (t : Branch) :
    vertices t false = matching t + reciprocal t false := by
  simpa [bit] using directed_count t false

/-- For the cubic root, three branches contribute analogously. -/
theorem cubic_root (a b c : Branch) :
    bit (free a || free b || free c) +
      vertices a (!(free b || free c)) +
      vertices b (!(free a || free c)) +
      vertices c (!(free a || free b)) =
    (matching a + matching b + matching c + bit (free a || free b || free c)) +
      (reciprocal a (!(free b || free c)) + reciprocal b (!(free a || free c)) +
       reciprocal c (!(free a || free b)) +
       bit ((!(free b || free c)) && free a) +
       bit ((!(free a || free c)) && free b) +
       bit ((!(free a || free b)) && free c)) := by
  rw [directed_count, directed_count, directed_count]
  omega

end CyclePredicate
