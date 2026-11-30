import Std

/-!
Tour-level ingredients for the binary differential TSP argument.
An Ore exchange reverses a segment, preserving the vertices and the total
weight of its internal edges. Distinct requested ports can be respected by
one orientation of each contracted block.
-/
namespace BinaryTourLifting
universe u

/-- Count admissible incidences on both sides of the directed path arcs. -/
theorem overlap {α : Type u} (left right : α → Bool) (xs : List α)
    (over : xs.length < (xs.filter left).length + (xs.filter right).length) :
    ∃ x ∈ xs, left x = true ∧ right x = true := by
  induction xs with
  | nil => simp at over
  | cons x xs ih =>
    cases hl : left x <;> cases hr : right x
    · have h : xs.length < (xs.filter left).length + (xs.filter right).length := by
        simp [List.filter, hl, hr] at over
        omega
      obtain ⟨z, hz, hc⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hc⟩
    · have h : xs.length < (xs.filter left).length + (xs.filter right).length := by
        simp [List.filter, hl, hr] at over
        omega
      obtain ⟨z, hz, hc⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hc⟩
    · have h : xs.length < (xs.filter left).length + (xs.filter right).length := by
        simp [List.filter, hl, hr] at over
        omega
      obtain ⟨z, hz, hc⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hc⟩
    · exact ⟨x, List.mem_cons_self x xs, hl, hr⟩

/-- Path price with named ends and an ordered list of interior vertices. -/
def pathPrice {α : Type u} (w : α → α → Int) (a : α) : List α → α → Int
  | [], b => w a b
  | x :: xs, b => w a x + pathPrice w x xs b

theorem pathPrice_snoc {α : Type u} (w : α → α → Int) (a b c : α) (xs : List α) :
    pathPrice w a (xs ++ [b]) c = pathPrice w a xs b + w b c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathPrice, ih, Int.add_assoc]

theorem pathPrice_reverse {α : Type u} (w : α → α → Int) (symm : ∀ a b, w a b = w b a)
    (a b : α) (xs : List α) :
    pathPrice w b xs.reverse a = pathPrice w a xs b := by
  induction xs generalizing a with
  | nil => exact symm b a
  | cons x xs ih =>
    rw [List.reverse_cons, pathPrice_snoc, ih]
    simp [pathPrice, symm x a, Int.add_comm]

/-- A two-edge exchange preserves the vertex list up to permutation, so a
spanning cycle with distinct vertices still visits each vertex exactly once. -/
theorem exchange_vertices {α : Type u} (head : List α) (y v : α) (middle : List α) :
    (head ++ (y :: middle ++ [v])).Perm (head ++ (v :: middle.reverse ++ [y])) := by
  apply List.Perm.append_left
  simpa [List.reverse_append, List.reverse_cons] using
    (List.reverse_perm (y :: middle ++ [v])).symm

/-- Old prices on the two new edges are one.  The removed interior edge costs
at most one and the artificially raised closing edge costs exactly one. -/
theorem exchange_value {α : Type u} (w : α → α → Int) (symm : ∀ a b, w a b = w b a)
    (u x y v : α) (before after : List α)
    (xv : w x v = 1) (yu : w y u = 1) (xy : w x y ≤ 1) :
    pathPrice w u before x + w x y + pathPrice w y after v + 1 ≤
      pathPrice w u before x + w x v + pathPrice w v after.reverse y + w y u := by
  rw [pathPrice_reverse w symm, xv, yu]
  omega

/-- The Boolean is the requested endpoint of the stored path.
If the incoming side has no request, use the outgoing side to orient it. -/
def orientation (incoming outgoing : Option Bool) : Bool :=
  match incoming, outgoing with
  | some p, _ => p
  | none, some p => !p
  | none, none => false

theorem opposite_ports (incoming outgoing : Option Bool)
    (compatible : ∀ p, ¬(incoming = some p ∧ outgoing = some p)) :
    (∀ p, incoming = some p → p = orientation incoming outgoing) ∧
    (∀ p, outgoing = some p → p = !(orientation incoming outgoing)) := by
  cases incoming with
  | none =>
    cases outgoing with
    | none => simp [orientation]
    | some port => cases port <;> simp [orientation]
  | some port =>
    cases outgoing with
    | none => cases port <;> simp [orientation]
    | some other =>
      cases port <;> cases other <;> simp_all [orientation]

/-- Port choices for any number of blocks can be made simultaneously. -/
theorem orient_all {Block : Type u} (incoming outgoing : Block → Option Bool)
    (compatible : ∀ b p, ¬(incoming b = some p ∧ outgoing b = some p)) :
    ∃ facing : Block → Bool, ∀ b,
      (∀ p, incoming b = some p → p = facing b) ∧
      (∀ p, outgoing b = some p → p = !(facing b)) :=
  ⟨fun b => orientation (incoming b) (outgoing b), fun b =>
    opposite_ports (incoming b) (outgoing b) (compatible b)⟩

#print axioms overlap
#print axioms exchange_vertices
#print axioms exchange_value
#print axioms orient_all

end BinaryTourLifting
