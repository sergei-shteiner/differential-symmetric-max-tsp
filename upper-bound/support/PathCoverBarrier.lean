import Std

/-! An exhaustive counterexample to passing from a sum of five path-forest
weights to a better-than-3/4 differential tour by completing one intact forest.
It is a barrier for these hypotheses only. -/

namespace PathCoverBarrier

def insertEverywhere (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertEverywhere a bs).map (b :: ·)

def orders : List α → List (List α)
  | [] => [[]]
  | a :: xs => (orders xs).flatMap (insertEverywhere a)

private theorem canInsert (a : α) (xs ys : List α) :
    xs ++ (a :: ys) ∈ insertEverywhere a (xs ++ ys) := by
  induction xs with
  | nil => cases ys <;> simp [insertEverywhere]
  | cons x xs ih =>
    apply List.mem_cons_of_mem
    exact List.mem_map_of_mem (f := (x :: ·)) ih

/-- The generator includes every permutation. This makes the exhaustive
checks below universal over Hamiltonian tours. -/
theorem all_orders {xs ys : List α} (p : ys.Perm xs) : ys ∈ orders xs := by
  induction xs generalizing ys with
  | nil =>
    have h := p.eq_nil
    simp [h, orders]
  | cons x xs ih =>
    have hx : x ∈ ys := p.mem_iff.mpr (by simp)
    obtain ⟨a, b, hab⟩ := List.append_of_mem hx
    subst ys
    have hm : (a ++ x :: b).Perm (x :: (a ++ b)) := List.perm_middle
    have hr := (hm.symm.trans p).cons_inv
    exact List.mem_flatMap.mpr ⟨a ++ b, ih hr, canInsert x a b⟩

abbrev Vertex := Fin 6
abbrev Edge := Vertex × Vertex

def edge (a b : Vertex) : Edge := if a ≤ b then (a,b) else (b,a)
def zeroEdges : List Edge := [(0,1), (0,5), (2,3), (2,5), (4,5)]
def unitWeight (e : Edge) : Nat := if e ∈ zeroEdges then 0 else 1

def tourEdgesFrom (a : Vertex) : List Vertex → List Edge
  | [] => [edge a 0]
  | v :: rest => edge a v :: tourEdgesFrom v rest

def weight (es : List Edge) : Nat := (es.map unitWeight).sum
def lengthOf (route : List Vertex) : Nat := weight (tourEdgesFrom 0 route)
def covers (route : List Vertex) (forest : List Edge) : Bool :=
  forest.all (fun e => (tourEdgesFrom 0 route).contains e)

def vertices : List Vertex := [1,2,3,4,5]
def p1 : List Edge := [(0,2),(0,3),(1,3),(1,5),(2,4)]
def p2 : List Edge := [(0,2),(0,4),(1,4),(1,5),(3,5)]
def p3 : List Edge := [(0,2),(1,5),(2,4),(3,4),(3,5)]
def p5 : List Edge := [(0,2),(0,4),(1,3),(1,5)]
def forests := [p1,p2,p3,p3,p5]
def cycleCover : List Edge := [(0,2),(2,4),(0,4),(1,3),(3,5),(1,5)]
def matching : List Edge := [(0,2),(1,5),(3,4)]
def reference := tourEdgesFrom 0 [3,5,1,4,2]

/-- Strong incidence identity: two copies of the two triangles, two of
the perfect matching, and one Hamiltonian cycle. -/
theorem incidence :
    forests.flatten.Perm (cycleCover ++ cycleCover ++ matching ++ matching ++ reference) := by
  decide

theorem auxiliary_weights :
    weight cycleCover = 6 ∧ weight matching = 3 ∧ weight reference = 6 ∧
      (forests.map weight).sum = 24 := by decide

theorem weight_at_most_cardinality (es : List Edge) : weight es ≤ es.length := by
  induction es with
  | nil => decide
  | cons e es ih =>
    change unitWeight e + weight es ≤ es.length + 1
    have he : unitWeight e ≤ 1 := by unfold unitWeight; split <;> decide
    omega

/-- Hence S and J attain the maximum even over all edge lists of the same
cardinality, which includes every cycle cover and perfect matching on K6. -/
theorem auxiliary_maximal (es : List Edge) :
    (es.length = 6 → weight es ≤ weight cycleCover) ∧
    (es.length = 3 → weight es ≤ weight matching) := by
  have h := weight_at_most_cardinality es
  obtain ⟨hs, hj, _⟩ := auxiliary_weights
  omega

private def accepts (route : List Vertex) : Bool :=
  decide (2 ≤ lengthOf route ∧ lengthOf route ≤ 6) &&
    forests.all (fun f => !(covers route f) || decide (lengthOf route ≤ 5))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : (orders vertices).all accepts = true := by decide

theorem tour_bounds (route : List Vertex) (valid : route.Perm vertices) :
    (2 ≤ lengthOf route ∧ lengthOf route ≤ 6) ∧
    ∀ f ∈ forests, covers route f = true → lengthOf route ≤ 5 := by
  have h := List.all_eq_true.mp checked route (all_orders valid)
  change (_ && _) = true at h
  have hh := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hh.1, ?_⟩
  intro f hf hc
  have hq := List.all_eq_true.mp hh.2 f hf
  simpa [hc] using hq

theorem completion_ceiling {route : List Vertex} (valid : route.Perm vertices)
    {f : List Edge} (shown : f ∈ forests) (extendsForest : covers route f = true) :
    4 * (lengthOf route - 2) ≤ 3 * (6 - 2) := by
  have h := (tour_bounds route valid).2 f shown extendsForest
  omega

theorem optima_attained :
    ([1,2,3,4,5] : List Vertex).Perm vertices ∧ lengthOf [1,2,3,4,5] = 2 ∧
    ([2,1,5,3,4] : List Vertex).Perm vertices ∧ lengthOf [2,1,5,3,4] = 6 := by decide

private def completionWitnesses : List (List Vertex) :=
  [[2,4,5,1,3], [2,3,5,1,4], [1,5,3,4,2], [1,5,3,4,2], [2,5,1,3,4]]

theorem each_forest_reaches_five :
    ∀ f ∈ forests, ∃ t : List Vertex,
      t.Perm vertices ∧ covers t f = true ∧ lengthOf t = 5 := by
  have witnesses : forests.all (fun f => completionWitnesses.any (fun t =>
    decide (t.Perm vertices) && covers t f && decide (lengthOf t = 5))) = true := by decide
  intro f hf
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp witnesses f hf)
  exact ⟨t, by simpa [and_assoc] using ht⟩

end PathCoverBarrier
