import TourAlgorithm

/-! Final steps of the ordinary construction of Dudycz, Marcinkowski, Paluch
and Rybicki, Sections 4 and 6. Edge bags retain multiplicity and store
undirected edges with their smaller endpoint first. Path classes include
singleton paths for any isolated vertices. -/
namespace OrdinaryColors
open TourAlgorithm PathSplice
abbrev Edge := Nat × Nat
abbrev Forest := List (Path Nat)

def edge (i j : Nat) : Edge := (min i j,max i j)

theorem edge_score (w : Weights) (sym : ∀ i j, w i j=w j i) (i j : Nat) :
    w (edge i j).1 (edge i j).2 = w i j := by
  by_cases le : i ≤ j
  · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : j ≤ i := by omega
    simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,sym i j]

def edgeWeight (w : Weights) (es : List Edge) := total (fun e => w e.1 e.2) es

def walkEdges (a : Nat) : List Nat → Nat → List Edge
  | [],z => [edge a z]
  | x::xs,z => edge a x :: walkEdges x xs z

def pathEdges : Path Nat → List Edge
  | .single _ => []
  | .chain a xs b => walkEdges a xs b

def classEdges (f : Forest) := f.flatMap pathEdges

private theorem walk_edge_score (w : Weights) (sym : ∀ i j, w i j = w j i)
    (a z : Nat) (xs : List Nat) : edgeWeight w (walkEdges a xs z) = walk w a xs z := by
  induction xs generalizing a with
  | nil => simp [walkEdges,edgeWeight,total,walk,edge_score w sym]
  | cons x xs ih =>
    change w (edge a x).1 (edge a x).2 + edgeWeight w (walkEdges x xs z) = _
    rw [edge_score w sym,ih]; rfl

theorem forest_score (w : Weights) (sym : ∀ i j, w i j = w j i)
    (f : Forest) : edgeWeight w (classEdges f) = insides w f := by
  induction f with
  | nil => rfl
  | cons p ps ih =>
    change edgeWeight w (pathEdges p ++ classEdges ps) = inside w p + insides w ps
    rw [show ∀ l r, edgeWeight w (l++r) = edgeWeight w l+edgeWeight w r from total_append _,ih]
    congr 1
    cases p with
    | single => rfl
    | chain a xs z => exact walk_edge_score w sym a z xs

theorem completion (w : Weights) (nn : ∀ i j, 0 ≤ w i j) (f : Forest) :
    insides w f ≤ cycleCost w (cities f) := by
  have joins (a z : Nat) (gs : Forest) : 0 ≤ connectors w a gs z := by
    induction gs generalizing a with
    | nil => exact nn a z
    | cons g gs ih => exact Int.add_nonneg (nn a g.first) (ih g.last)
  cases f with
  | nil => simp [insides,cities,cycleCost]
  | cons p ps => rw [cycle_decomposition]; have := joins p.last p.first ps; omega

/-- Complete each class into an actual tour and return the heaviest one
(including the input ordering as a fallback). The class list has five entries
in the general construction; the same routine also handles the no-kite case
with three entries. -/
def finish (w : Weights) (vs : List Nat) (classes : List Forest) : List Nat :=
  best (cycleCost w) vs (classes.map cities)

theorem finish_tour (w : Weights) (vs : List Nat) (classes : List Forest)
    (spans : ∀ f ∈ classes, (cities f).Perm vs) : (finish w vs classes).Perm vs := by
  rcases List.mem_cons.mp (best_spec (cycleCost w) vs (classes.map cities)).1 with h|h
  · rw [show finish w vs classes = vs from h]
  · obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
    change cities f = finish w vs classes at eq
    rw [←eq]; exact spans f hf

theorem all_charge (w : Weights) (sym : ∀ i j, w i j=w j i)
    (nn : ∀ i j, 0 ≤ w i j) (vs : List Nat) (classes : List Forest) :
    edgeWeight w (classes.flatMap classEdges) ≤ (classes.length : Int)*cycleCost w (finish w vs classes) := by
  change total (fun e : Edge => w e.1 e.2) (classes.flatMap classEdges) ≤ _
  rw [total_flatMap]
  apply total_bound
  intro f hf
  have covered := (best_spec (cycleCost w) vs (classes.map cities)).2
    (cities f) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
  change edgeWeight w (classEdges f) ≤ _
  rw [forest_score w sym f]
  exact Int.le_trans (completion w nn f) covered

/-- Round the two half-edge sets from the relaxed cover by retaining the
heavier set, preserving its actual total doubled half-edge score. -/
def heavier (w : Weights) (a b : List Edge) :=
  if edgeWeight w b ≤ edgeWeight w a then a else b

theorem round_half_edges (w : Weights) (whole z₁ z₂ : List Edge) :
    2*edgeWeight w whole + edgeWeight w z₁ + edgeWeight w z₂ ≤
      2*edgeWeight w (whole ++ heavier w z₁ z₂) := by
  rw [show ∀ l r, edgeWeight w (l++r) = edgeWeight w l+edgeWeight w r from total_append _]
  unfold heavier
  split <;> omega

/-- Given the structural output of the paper's coloring stages, Section 6
returns a certified ordinary tour. The exchange of edges between graphs
preserves the full multiset across the five colors. The numerical hypotheses
belong to three independent relaxations. -/
theorem five_classes (w : Weights) (vs : List Nat) (sym : ∀ i j, w i j=w j i)
    (nn : ∀ i j, 0 ≤ w i j) (H : Int)
    (cover matching whole z₁ z₂ : List Edge) (classes : List Forest)
    (five : classes.length=5) (spans : ∀ f ∈ classes, (cities f).Perm vs)
    (partition : (classes.flatMap classEdges).Perm
      (cover ++ cover ++ matching ++ matching ++ (whole ++ heavier w z₁ z₂)))
    (cycle_bound : H ≤ edgeWeight w cover) (match_bound : H ≤ 2*edgeWeight w matching)
    (relaxed_bound : 2*H ≤ 2*edgeWeight w whole + edgeWeight w z₁ + edgeWeight w z₂) :
    (finish w vs classes).Perm vs ∧ 4*H ≤ 5*cycleCost w (finish w vs classes) := by
  have bound := all_charge w sym nn vs classes
  rw [five] at bound
  change edgeWeight w (classes.flatMap classEdges) ≤ 5*cycleCost w (finish w vs classes) at bound
  have weights : edgeWeight w _ = edgeWeight w _ := total_perm _ partition
  have append (l r : List Edge) : edgeWeight w (l++r) = edgeWeight w l + edgeWeight w r := total_append _ l r
  have round := round_half_edges w whole z₁ z₂
  rw [weights] at bound
  simp only [append] at bound round
  exact ⟨finish_tour w vs classes spans,by omega⟩


/-- The first/third/etc. edges of an even cyclic listing, considered as a matching. -/
def pairs : List Nat → List Edge
  | u::v::xs => edge u v :: pairs xs
  | _ => []

def endpoints (bag : List Edge) := bag.flatMap (fun e => [e.1,e.2])

private theorem pair_nodes (xs : List Nat) (even : xs.length % 2 = 0) :
    (endpoints (pairs xs)).Perm xs := by
  induction xs using pairs.induct with
  | case1 a b xs ih =>
    have tail := ih (by simp at even; omega)
    have order : [min a b,max a b].Perm [a,b] := by
      by_cases h : a ≤ b
      · simp [Nat.min_eq_left h,Nat.max_eq_right h]
      · rw [Nat.min_eq_right (show b ≤ a by omega), Nat.max_eq_left (show b ≤ a by omega)]
        exact List.Perm.swap _ _ _
    exact order.append tail
  | case2 xs a =>
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      cases xs with
      | nil => simp at even
      | cons y ys => exact False.elim (a x y ys rfl)

private theorem alternation (w : Weights) (sym : ∀ i j, w i j=w j i)
    (a z : Nat) (xs : List Nat) (even : xs.length%2=0) :
    edgeWeight w (pairs (a::(xs++[z]))) + edgeWeight w (pairs xs) = walk w a xs z := by
  induction xs using pairs.induct generalizing a with
  | case1 b c xs ih =>
    have tail := ih c (by simp at even; omega)
    change (w (edge a b).1 (edge a b).2 + edgeWeight w (pairs (c::(xs++[z])))) +
      (w (edge b c).1 (edge b c).2 + edgeWeight w (pairs xs)) = w a b + (w b c + walk w c xs z)
    rw [edge_score w sym,edge_score w sym]; omega
  | case2 xs ex =>
    cases xs with
    | nil => simp [pairs,edgeWeight,total,walk,edge_score w sym]
    | cons x xs => cases xs with
      | nil => simp at even
      | cons y ys => exact False.elim (ex x y ys rfl)

/-- Alternate edges of the actual optimum tour are two feasible perfect
matchings. Thus the maximum perfect matching pays half the optimum. -/
theorem matching_bound (w : Weights) (sym : ∀ i j, w i j=w j i) (vs : List Nat)
    (even : vs.length%2=0) (large : 2 ≤ vs.length) (matching : List Edge)
    (dominates : ∀ bag : List Edge, (endpoints bag).Perm vs → edgeWeight w bag ≤ edgeWeight w matching) :
    cycleCost w (exact w vs).val ≤ 2*edgeWeight w matching := by
  obtain ⟨xs,perm⟩ := exact w vs
  change cycleCost w xs ≤ _
  cases xs with
  | nil => have := perm.length_eq; simp at this; omega
  | cons a xs => cases xs with
    | nil => have := perm.length_eq; simp at this; omega
    | cons b tail =>
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have alt := alternation w sym b a tail (by omega)
      have oddPart := dominates (pairs (a::b::tail)) ((pair_nodes _ (by simp; omega)).trans perm)
      have rp : (b::(tail++[a])).Perm vs := (List.perm_append_comm (l₁ := b::tail) (l₂ := [a])).trans perm
      have evenPart := dominates (pairs (b::(tail++[a]))) ((pair_nodes _ (rp.length_eq ▸ even)).trans rp)
      change w (edge a b).1 (edge a b).2 + edgeWeight w (pairs tail) ≤ _ at oddPart
      rw [edge_score w sym] at oddPart
      change w a b + walk w b tail a ≤ _
      omega

/-- Edge multiset of one cycle, including its closing edge. -/
def circuit : List Nat → List Edge
  | [] => []
  | a::xs => walkEdges a xs a

/-- A single Hamiltonian cycle is one feasible cycle cover. -/
theorem cover_bound (w : Weights) (sym : ∀ i j, w i j=w j i) (vs : List Nat)
    (large : 3 ≤ vs.length) (cover : List Edge)
    (dominates : ∀ tours : List (List Nat), tours.flatten.Perm vs →
      (∀ xs ∈ tours, 3 ≤ xs.length) → edgeWeight w (tours.flatMap circuit) ≤ edgeWeight w cover) :
    cycleCost w (exact w vs).val ≤ edgeWeight w cover := by
  let t := (exact w vs).val
  have pm : t.Perm vs := (exact w vs).property
  have cap := dominates [t] (by simpa using pm)
    (by intro xs mem; have eq : xs=t := by simpa using mem
        simpa only [eq,pm.length_eq] using large)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at cap
  change cycleCost w t ≤ _
  have score (ys : List Nat) : edgeWeight w (circuit ys) = cycleCost w ys := by
    cases ys with
    | nil => rfl
    | cons a xs => exact walk_edge_score w sym a a xs
  rwa [score] at cap

theorem unit_weight (xs : List Edge) : edgeWeight (fun _ _ => 1) xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + edgeWeight (fun _ _ => 1) xs = _
    rw [ih,List.length_cons]; omega

private theorem circuit_length (s : List Nat) : (circuit s).length=s.length := by
  have path (a z : Nat) (xs : List Nat) : (walkEdges a xs z).length=xs.length+1 := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => simp [walkEdges,ih]
  cases s with | nil => rfl | cons a xs => exact path a a xs

theorem cover_length (cs : List (List Nat)) : (cs.flatMap circuit).length=cs.flatten.length := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp only [List.flatMap_cons,List.flatten_cons,List.length_append,ih,circuit_length]

theorem endpoints_length (bag : List Edge) : (endpoints bag).length = 2*bag.length := by
  induction bag with
  | nil => rfl
  | cons e es ih => change (endpoints es).length+2 = 2*(es.length+1); omega

end OrdinaryColors
#print axioms OrdinaryColors.finish_tour
#print axioms OrdinaryColors.round_half_edges
#print axioms OrdinaryColors.five_classes
#print axioms OrdinaryColors.matching_bound
#print axioms OrdinaryColors.cover_bound
