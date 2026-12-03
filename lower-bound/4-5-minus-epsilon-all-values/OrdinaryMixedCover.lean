import OrdinaryRainbowNetworkInput
import OrdinaryReservedTour

/-! Ordinary (nonnegative, symmetric) tours for mixed short and long covers.
No colors, edge reservations or path decompositions are supplied. The side
labels are tested only on matching edges between two short cycles. -/
namespace OrdinaryMixedCover
open OrdinaryRainbowNetworkInput OrdinaryColors TourAlgorithm PathSplice

def tour (w : Weights) (vs : List Nat) (cs : List (List Nat)) (m : List Edge)
    (pm : (endpoints m).Perm cs.flatten) (fixed start : Row cs → Bool) :=
  let sided := sideWith pm fixed start
  let choices := reservedWith pm fixed start
  OrdinaryReservedTour.tour w vs cs m sided choices

theorem short_cover (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (vs : List Nat) (distinct : vs.Nodup) (cs : List (List Nat)) (m : List Edge)
    (spans : cs.flatten.Perm vs) (perfect : (endpoints m).Perm vs) (start : Row cs → Bool)
    (enough : ∀ i : Row cs, (cs.get i).length < 5 →
      3 ≤ ((List.finRange m.length).filter (touches cs m i)).length)
    (proper : ShortSides cs m start)
    (H : Int) (cover : H ≤ edgeWeight w (cs.flatMap circuit)) (matching : H ≤ 2*edgeWeight w m) :
    let out := tour w vs cs m (perfect.trans spans.symm) (shortRow cs) start
    out.Perm vs ∧ 5*H ≤ 6*cycleCost w out := by
  obtain ⟨ok,size,touch⟩ := reserves_short (spans.nodup_iff.mpr distinct) (perfect.trans spans.symm) start enough proper
  exact OrdinaryReservedTour.five_sixths cs m vs _ _ ok size touch distinct spans perfect w sym nn H cover matching

/-- Applied to actual maximum cover and matching on an even instance, the
comparator in the conclusion is the optimal Hamiltonian tour. -/
theorem of_optima (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (vs : List Nat) (distinct : vs.Nodup) (large : 3 ≤ vs.length) (even : vs.length%2=0)
    (cs : List (List Nat)) (m : List Edge) (spans : cs.flatten.Perm vs) (perfect : (endpoints m).Perm vs)
    (start : Row cs → Bool) (enough : ∀ i : Row cs, (cs.get i).length < 5 →
      3 ≤ ((List.finRange m.length).filter (touches cs m i)).length)
    (proper : ShortSides cs m start)
    (bestC : ∀ ts : List (List Nat), ts.flatten.Perm vs → (∀ t ∈ ts, 3 ≤ t.length) →
      edgeWeight w (ts.flatMap circuit) ≤ edgeWeight w (cs.flatMap circuit))
    (bestM : ∀ ms : List Edge, (endpoints ms).Perm vs → edgeWeight w ms ≤ edgeWeight w m) :
    let out := tour w vs cs m (perfect.trans spans.symm) (shortRow cs) start
    out.Perm vs ∧ 5*cycleCost w (exact w vs).val ≤ 6*cycleCost w out :=
  short_cover w sym nn vs distinct cs m spans perfect start enough proper _
    (cover_bound w sym vs large _ bestC) (matching_bound w sym vs even (by omega) m bestM)

theorem triangles_and_long (w : Weights) (sym : ∀ i j, w i j = w j i) (nn : ∀ i j, 0 ≤ w i j)
    (vs : List Nat) (distinct : vs.Nodup) (cs : List (List Nat)) (m : List Edge)
    (spans : cs.flatten.Perm vs) (perfect : (endpoints m).Perm vs) (start : Row cs → Bool)
    (lengths : ∀ i : Row cs, (cs.get i).length = 3 ∨ 5 ≤ (cs.get i).length)
    (external : ∀ i : Row cs, (cs.get i).length=3 → ∀ e : ID m,
      (m.get e).1 ∈ cs.get i → (m.get e).2 ∉ cs.get i)
    (proper : TriangleSides cs m start)
    (H : Int) (cover : H ≤ edgeWeight w (cs.flatMap circuit)) (matching : H ≤ 2*edgeWeight w m) :
    let out := tour w vs cs m (perfect.trans spans.symm) (frozen cs) start
    out.Perm vs ∧ 5*H ≤ 6*cycleCost w out := by
  obtain ⟨ok,size,touch⟩ := reserves (spans.nodup_iff.mpr distinct) (perfect.trans spans.symm) start lengths external proper
  exact OrdinaryReservedTour.five_sixths cs m vs _ _ ok size touch distinct spans perfect w sym nn H cover matching

end OrdinaryMixedCover
#print axioms OrdinaryMixedCover.short_cover
#print axioms OrdinaryMixedCover.of_optima
#print axioms OrdinaryMixedCover.triangles_and_long
