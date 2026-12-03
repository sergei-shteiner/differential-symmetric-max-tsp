import Solver
import Mathlib.Data.List.Nodup

/-! Transport a tour algorithm on consecutive indices to arbitrary city labels.
The weight functions outside the finite index set are total as required by
the solver interface. Only entries in the city list are scored. -/
namespace OrdinaryOnLabels
open FourFifthsSolver TourAlgorithm PathSplice

def city (vs : List Nat) (i : Nat) := vs[i]?.getD 0

def costs (w : Weights) (vs : List Nat) : Weights :=
  fun i j => w (city vs i) (city vs j)

private theorem list_cities (vs : List Nat) : (List.range vs.length).map (city vs) = vs := by
  apply List.ext_getElem
  · simp
  · intro i h hi
    simp [city,List.getElem?_eq_getElem hi]

def onLabels (o : Ordinary) (vs : List Nat) (w : Weights) : Tour vs :=
  let t := o (List.range vs.length) (costs w vs)
  ⟨t.val.map (city vs), by
    have mapped := t.property.map (city vs)
    rwa [list_cities] at mapped⟩

private theorem indices (vs : List Nat) (nd : vs.Nodup) :
    vs.map (fun x => vs.indexOf x) = List.range vs.length := by
  apply List.ext_getElem
  · simp
  · intro i h hr
    simp [List.indexOf_getElem,nd]

def comparison (vs : List Nat) (nd : vs.Nodup) (t : Tour vs) : Tour (List.range vs.length) :=
  ⟨t.val.map (fun x => vs.indexOf x),indices vs nd ▸ t.property.map _⟩

private theorem relabel_score (w : Weights) (vs xs : List Nat) :
    cycleCost w (xs.map (city vs)) = cycleCost (costs w vs) xs := by
  have move (a z : Nat) (ys : List Nat) :
      walk w (city vs a) (ys.map (city vs)) (city vs z) = walk (costs w vs) a ys z := by
    induction ys generalizing a with
    | nil => rfl
    | cons b bs ih => exact congrArg (w (city vs a) (city vs b) + ·) (ih b)
  cases xs with
  | nil => rfl
  | cons a xs => exact move a a xs

theorem output_score (o : Ordinary) (vs : List Nat) (w : Weights) :
    cycleCost w (onLabels o vs w).val =
      cycleCost (costs w vs) (o (List.range vs.length) (costs w vs)).val := relabel_score ..

theorem comparison_score (vs : List Nat) (nd : vs.Nodup) (w : Weights) (t : Tour vs) :
    cycleCost (costs w vs) (comparison vs nd t).val = cycleCost w t.val := by
  rw [←relabel_score]
  apply congrArg (cycleCost w)
  change (t.val.map _).map _ = _
  rw [List.map_map,List.map_congr_left (g := id) (by
    intro x hx
    have mem := t.property.mem_iff.mp hx
    simp [city, List.getElem?_indexOf mem])]
  exact List.map_id _

/-- Coefficients and order cutoff are arbitrary and may be specialized
separately at each order. -/
theorem transfer (o : Ordinary) (vs : List Nat) (nd : vs.Nodup) (w : Weights) (t : Tour vs)
    (p q : Int) (h : ∀ s : Tour (List.range vs.length),
      p*cycleCost (costs w vs) s.val ≤
        q*cycleCost (costs w vs) (o (List.range vs.length) (costs w vs)).val) :
    p*cycleCost w t.val ≤ q*cycleCost w (onLabels o vs w).val := by
  rw [output_score,←comparison_score vs nd w t]
  exact h _

end OrdinaryOnLabels
#print axioms OrdinaryOnLabels.output_score
#print axioms OrdinaryOnLabels.comparison_score
#print axioms OrdinaryOnLabels.transfer
