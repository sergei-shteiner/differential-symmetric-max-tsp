import OrdinaryFourPortDecode
import OrdinaryCutDensity

/-! Every marked triangle or square in the actual auxiliary graph has at
least two exterior whole-edge incidences. The statement permits arbitrary
mixtures of the two kinds of kites. -/
namespace OrdinaryCutDensityKite
open OrdinaryDual OrdinaryKiteCycles OrdinaryKiteCatalogue OrdinaryRelaxedCover OrdinaryCoverGraph
  OrdinaryCoverGadgets OrdinaryCoverAssembly OrdinaryFourPortDecode Finset OrdinaryTourLift
open scoped BigOperators
variable {n : Nat}

private theorem inactive : ∀ (k : Kite) (q : Fin 4), order k ≤ q.val →
    rowTags k (.inl q) = [] := by intro k; cases k <;> decide

theorem corner (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (i : K d) (q : Fin 4) (active : q.val < order (shape d i)) :
    load (plain d) (restrict X none) (city d i q) +
      count (selected (restrict X (some i))) (rowTags (shape d i) (.inl q)) = 2 := by
  let atCorner (j : K d) (r : Fin 4) := count (selected (restrict X (some j))) (rowTags (shape d j) (.inl r))
  let visit (j : K d) (r : Fin 4) := if city d j r=city d i q then atCorner j r else 0
  have global := (OrdinaryRelaxedCover.valid d X ok).1 (city d i q)
  change _ + ∑ j, ∑ r, visit j r = 2 at global
  have outer (j : K d) (ne : j ≠ i) : ∑ r, visit j r = 0 := by
    apply sum_eq_zero
    intro r _
    by_cases activeR : r.val < order (shape d j)
    · have off : city d j r ≠ city d i q := fun eq =>
        ne (disjoint d.large d.cycles d.mark d.unique j i r q activeR active eq)
      simp [visit,off]
    · have empty := inactive (shape d j) r (by omega)
      simp [visit,atCorner,empty,count]
  have only : ∑ j, ∑ r, visit j r = atCorner i q := by
    rw [sum_eq_single i (fun j _ ne => outer j ne) (by simp)]
    rw [sum_eq_single q]
    · simp [visit]
    · intro r _ ne
      have off : city d i r ≠ city d i q := fun eq => ne (label_injective d.large d.cycles d.mark d.unique i eq)
      simp [visit,off]
    · simp
  rwa [only] at global

private theorem slot_count (k : Kite) (f : Nat → Bool) :
    (∑ q : Fin 4, if q.val < order k then count f (rowTags k (.inl q)) else 0) = count f (slots k) := by
  rw [Fin.sum_univ_four]
  cases k with
  | triangle =>
    change count f [0,2] + count f [1,4] + count f [3,5] + 0 = count f [0,1,2,3,4,5]
    simp [count]; omega
  | square =>
    change count f [0,7,8] + count f [1,2,10] + count f [3,4,9] + count f [5,6,11] =
      count f [0,1,2,3,4,5,6,7,8,9,10,11]
    simp [count]; omega

def outside (d : Data n) (X : TagSet d) (i : K d) :=
  ∑ q : Fin 4, if q.val < order (shape d i) then (atCity d X (city d i q)).length else 0

/-- This counts the incidences on actual selected plain edges named by
their identifiers in the executable relaxation. No optimality is needed. -/
theorem exterior_balance (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X) (i : K d) :
    outside d X i + count (selected (restrict X (some i))) (slots (shape d i)) = 2*order (shape d i) := by
  let k := shape d i
  let f := selected (restrict X (some i))
  have eq (q : Fin 4) : (if q.val<order k then (atCity d X (city d i q)).length else 0) +
      (if q.val<order k then count f (rowTags k (.inl q)) else 0) = if q.val < order k then 2 else 0 := by
    by_cases a : q.val<order k
    · simp only [a,if_true,atCity_length]; exact corner d X ok i q a
    · simp [a]
  have both : (∑ q : Fin 4, ((if q.val<order k then (atCity d X (city d i q)).length else 0) +
      (if q.val<order k then count f (rowTags k (.inl q)) else 0))) =
      ∑ q : Fin 4, (if q.val < order k then 2 else 0 : Nat) :=
    Finset.sum_congr rfl (fun q _ => eq q)
  change _ = ∑ q : Fin 4, (if q.val < order k then 2 else 0 : Nat) at both
  rw [sum_add_distrib,slot_count] at both
  have demand : ∀ k : Kite, (∑ q : Fin 4, if q.val < order k then 2 else 0 : Nat) = 2*order k := by
    intro sh; cases sh <;> decide
  exact both.trans (demand k)

theorem marked_exits (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X) (i : K d) :
    2 ≤ outside d X i := by
  have bound := (OrdinaryRelaxedCover.valid d X ok).2 i
  have eq := exterior_balance d X ok i
  generalize sh : shape d i = k at bound eq
  cases k with
  | triangle =>
    change count (selected (restrict X (some i))) (slots .triangle) + 2*_ = 4 at bound
    change outside d X i + _ = 6 at eq
    omega
  | square =>
    change count (selected (restrict X (some i))) (slots .square) + 2*_ = 6 at bound
    change outside d X i + _ = 8 at eq
    omega

private theorem slot_pair : ∀ (k : Kite) (q r : Fin 4),
    q.val < order k → r.val < order k → q ≠ r →
    ∃ e : Fin 6, e.val < (edges k).length ∧
      (endsOf k e = (q,r) ∨ endsOf k e = (r,q)) := by intro k; cases k <;> decide

set_option maxHeartbeats 1800000 in
/-- A named selected plain edge cannot visit two different real corners
of the same kite. This rules out counting an internal plain edge twice in
the exterior bound. -/
theorem exterior_once (d : Data n) (X : TagSet d) (i : K d) (q r : Fin 4)
    (aq : q.val < order (shape d i)) (ar : r.val < order (shape d i)) (id : ID d X)
    (atQ : id ∈ atCity d X (city d i q)) (atR : id ∈ atCity d X (city d i r)) : q=r := by
  by_contra ne
  let e := (wires d X).get id
  have ab := (atCity_iff ..).mp atQ
  have cd := (atCity_iff ..).mp atR
  change e.val.1 = city d i q ∨ e.val.2 = city d i q at ab
  change e.val.1 = city d i r ∨ e.val.2 = city d i r at cd
  obtain ⟨j,hj,ends⟩ := slot_pair (shape d i) q r aq ar ne
  have diff : city d i q ≠ city d i r := fun h => ne (label_injective d.large d.cycles d.mark d.unique i h)
  apply e.property.2
  refine ⟨i,j,hj,?_⟩
  unfold kiteEdge
  rcases ends with ends|ends <;> rw [ends] <;> rcases ab with l|l <;> rcases cd with r|r <;>
    first | exact False.elim (diff (l.symm.trans r)) | simp [l,r,OrdinaryColors.edge,min_comm,max_comm]

end OrdinaryCutDensityKite
#print axioms OrdinaryCutDensityKite.corner
#print axioms OrdinaryCutDensityKite.marked_exits
#print axioms OrdinaryCutDensityKite.exterior_once
