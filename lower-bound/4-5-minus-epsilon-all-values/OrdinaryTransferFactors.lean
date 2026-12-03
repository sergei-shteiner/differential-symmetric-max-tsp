import OrdinaryInitialPipeline

/-! Exact reference backend for the degree-one and degree-two optimizations.
It enumerates the subsets of the original undirected edge set. It is
executable and exponential. The tour algorithm can instead use any backend
returning optimal feasible sets, including certified matching outputs. -/
namespace OrdinaryTransferFactors
open TourAlgorithm PathSplice OrdinaryFactor OrdinaryDual OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryColors
open private cost from OrdinaryInitialOptimizationFactor

abbrev Backend := (n k : Nat) → Weights → Finset (EdgeId n)

def OptimalSet {n : Nat} (k : Nat) (w : Weights) (x : Finset (EdgeId n)) : Prop :=
  Feasible (complete n) (fun _ => k) x ∧
  ∀ y, Feasible (complete n) (fun _ => k) y → edgeWeight w (edgeList y) ≤ edgeWeight w (edgeList x)

def Correct (backend : Backend) : Prop :=
  ∀ n k w, (∃ x, Feasible (complete n) (fun _ => k) x) → OptimalSet k w (backend n k w)

private def valid (n k : Nat) (x : Finset (EdgeId n)) : Bool :=
  (List.finRange n).all (fun i => decide ((∑ e ∈ x, degreeAt (complete n) i e) = k))

private theorem valid_iff (n k : Nat) (x : Finset (EdgeId n)) :
    valid n k x = true ↔ Feasible (complete n) (fun _ => k) x := by
  simp [valid,Feasible]

def candidates (n k : Nat) : List (Finset (EdgeId n)) :=
  let allEdges := (Finset.univ : Finset (EdgeId n)).sort (· ≤ ·)
  (allEdges.sublists.map List.toFinset).filter (valid n k)

private theorem listed {n k : Nat} (x : Finset (EdgeId n)) :
    x ∈ candidates n k ↔ Feasible (complete n) (fun _ => k) x := by
  unfold candidates
  simp only [List.mem_filter,valid_iff,and_iff_right_iff_imp]
  intro _
  let allEdges := (Finset.univ : Finset (EdgeId n)).sort (· ≤ ·)
  let edges := allEdges.filter (fun e => decide (e∈x))
  refine List.mem_map.mpr ⟨edges,List.mem_sublists.mpr (List.filter_sublist _),?_⟩
  ext e
  simp [edges,allEdges]

def reference (n k : Nat) (w : Weights) : Finset (EdgeId n) :=
  selectBest (fun x => edgeWeight w (edgeList x)) ∅ (candidates n k)

theorem reference_correct : Correct reference := by
  intro n k w available
  obtain ⟨x,hx⟩ := available
  have present := (listed x).mpr hx
  cases h : candidates n k with
  | nil => simp [h] at present
  | cons a xs =>
    let f := fun u : Finset (EdgeId n) => edgeWeight w (edgeList u)
    have member := (best_spec f a xs).1
    have winner : reference n k w = best f a xs := by simp [reference,h,selectBest,f]
    rw [winner]
    refine ⟨(listed _).mp (h ▸ member),?_⟩
    intro y hy
    exact (best_spec f a xs).2 y (h ▸ (listed y).mpr hy)

theorem realize {n k : Nat} (w : Weights) (x : Finset (EdgeId n)) (hx : OptimalSet k w x) :
    ∃ m : First n k, chosen m = x ∧ OptimalFirst w m := by
  obtain ⟨m,hm⟩ := (feasible_iff (complete n) (fun _ => k) x).mp hx.1
  refine ⟨m,hm,fun t => ?_⟩
  rw [matchingWeight_eq,matchingWeight_eq,hm,←cost,←cost]
  exact_mod_cast hx.2 (chosen t) (projection t)

theorem cover_feasible (n : Nat) (big : 3≤n) :
    ∃ x, Feasible (complete n) (fun _ => 2) x := by
  obtain ⟨m,_⟩ := @cover_exists n (fun _ _ => 0) big
  exact ⟨_,projection m⟩

theorem matching_feasible (n : Nat) (even : n%2=0) :
    ∃ x, Feasible (complete n) (fun _ => 1) x := by
  obtain ⟨m,_⟩ := @matching_exists n (fun _ _ => 0) even
  exact ⟨_,projection m⟩

end OrdinaryTransferFactors
#print axioms OrdinaryTransferFactors.reference_correct
#print axioms OrdinaryTransferFactors.realize
