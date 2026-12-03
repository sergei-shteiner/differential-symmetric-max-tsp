import OrdinaryUncoveredLongDegree
import OrdinaryExteriorTriangleQuotaPrice

/-! When no side of a selected triangle has four copies in the source,
all its matching edges leave the triangle. Each of its three vertices
then has exactly eight incidences in the physical multigraph. -/
namespace OrdinaryExteriorUnmarkedDegree
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceOrientation OrdinaryFiveSimpleSource OrdinaryTightKiteGuarantee OrdinaryColors TourAlgorithm
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorTriangleQuotaPrice (side)
open private aligned_perm from OrdinaryRelaxedCover
open private same_row from OrdinaryUncoveredLongDegree
open private on_rim from OrdinaryExteriorThroughTriangle
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
set_option maxHeartbeats 1500000

private theorem unmarked_of_empty {n : Nat} (h : 5≤n) (cs : List (List (Fin n)))
    (uniq : cs.flatten.Nodup) (es : List Edge) (i : Fin (ofMatching h cs uniq es).cycles.length)
    (r : List (Fin n)) (read : (ofMatching h cs uniq es).cycles.get i=r)
    (empty : (es.filter (fun e => e.1∈r.map Fin.val ∧ e.2∈r.map Fin.val))=[]) :
    (ofMatching h cs uniq es).mark i=false := by
  subst r
  let names := ((cs.map (align es)).get i).map Fin.val
  let ct := (es.filter (fun e => e.1∈names ∧ e.2∈names)).length
  change (names.length == 3 && ct == 1 || names.length == 4 && ct == 2)=false
  have zero : ct=0 := congrArg List.length empty
  simp [zero]

/-- If all matching partners of a selected cycle are external, each of
its cities keeps degree two in the selected rounded bag. In particular
this verifies the local degree condition in the three-crossing case. -/
private theorem rounded_external {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (r : List (Fin n)) (hr : r∈cyclesOf c)
    (crossing : ∀e∈edgeList (chosen m),¬ (e.1∈r.map Fin.val ∧ e.2∈r.map Fin.val))
    (v : Fin n) (hv : v∈r) :
    (endpoints (heavyBag (relaxed h c m) (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) w)).count v.val=2 := by
  let d := relaxed h c m; let M := edgeList (chosen m); let row := align M r
  have p : row.Perm r := aligned_perm M r
  have mem : row∈d.cycles := List.mem_map.mpr ⟨r,hr,rfl⟩
  have empty : (M.filter (fun e => e.1∈row.map Fin.val ∧ e.2∈row.map Fin.val))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨em,ends⟩ := List.mem_filter.mp he
    have both : e.1∈row.map Fin.val ∧ e.2∈row.map Fin.val := of_decide_eq_true ends
    exact crossing e em ⟨(p.map Fin.val).mem_iff.mp both.1,(p.map Fin.val).mem_iff.mp both.2⟩
  have outside (i : K d) : v∉OrdinarySourceCutBalance.body d i := by
    intro hit
    have eq := same_row d.cycles d.unique mem (List.get_mem ..) v (p.mem_iff.mpr hv) (List.mem_toFinset.mp hit)
    have mark := i.property.1
    have unmarked := unmarked_of_empty h (cyclesOf c) (cyclesOf_unique c) M i.val row eq empty
    exact Bool.noConfusion (unmarked.symm.trans mark)
  unfold heavyBag heavier; dsimp only; split
  · exact OrdinarySourceCutBalance.outside_degree d (chosen x) (projection x) true v outside
  · exact OrdinarySourceCutBalance.outside_degree d (chosen x) (projection x) false v outside

/-- This degree statement works for every selected cycle whose matching
partners are all outside, including short cycles. -/
theorem physical_external (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (r : List (Fin n)) (hr : r∈cyclesOf c)
    (external : ∀e∈edgeList (chosen m), ¬(e.1∈r.map Fin.val ∧ e.2∈r.map Fin.val))
    (y : Fin n) (hy : y∈r) : (endpoints (physicalBag h c m x w)).count y.val=8 := by
  let C := edgeList (chosen c); let M := edgeList (chosen m); let d := relaxed h c m
  let R := heavyBag d (chosen x) C M w
  have dr : (endpoints R).count y.val=2 := rounded_external h c m x w r hr external y hy
  have degree {k : Nat} (p : First n k) : (endpoints (edgeList (chosen p))).count y.val=k := by
    rw [selected_degree _ (projection p),List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr y.isLt),Nat.mul_one]
  have app (a b : List Edge) : (endpoints (a++b)).count y.val=(endpoints a).count y.val+(endpoints b).count y.val := by simp [endpoints]
  change (endpoints (C++C++M++M++R)).count y.val=8
  simp only [app,dr,show (endpoints C).count y.val=2 from degree c,show (endpoints M).count y.val=1 from degree m]

/-- Any internal matching edge on a triangle is already a rim edge. Its
two cover copies and two matching copies force multiplicity at least four. -/
theorem matching_external (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (light : ∀j,(innerBag (physicalBag h c m x w) [u,v,z].toFinset).count (side u.val v.val z.val j)<4) :
    ∀e∈edgeList (chosen m), ¬(e.1∈[u,v,z].map Fin.val ∧ e.2∈[u,v,z].map Fin.val) := by
  intro e hm both
  let r := [u,v,z]
  let U := r.toFinset
  let H := physicalBag h c m x w
  have rim := on_rim e (r.map Fin.val) rfl (edgeList_strict _ _ hm) both.1 both.2
  have hc := (cyclesOf_edges c).mem_iff.mp (List.mem_flatMap.mpr ⟨r,hr,rim⟩)
  have si : e=side u.val v.val z.val 0 ∨ e=side u.val v.val z.val 1 ∨ e=side u.val v.val z.val 2 := by
    change e∈[edge u.val v.val,edge v.val z.val,edge z.val u.val] at rim
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rim
    exact rim.elim (fun q => Or.inr (Or.inr q)) (fun q => q.elim Or.inl (fun eq => Or.inr (Or.inl eq)))
  have lab (v' : Nat) (hv : v'∈r.map Fin.val) : v'∈labels U := by
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp hv
    exact Finset.mem_image.mpr ⟨t,List.mem_toFinset.mpr ht,eq⟩
  have inside : OrdinarySourceTightPacking.inside U e=true := decide_eq_true ⟨lab _ both.1,lab _ both.2⟩
  have counted : (innerBag H U).count e=H.count e := List.count_filter inside
  have small : (innerBag H U).count e<4 := by
    rcases si with q|q|q <;> rw [q] <;> apply light
  rw [counted] at small
  unfold H physicalBag at small
  dsimp only at small
  simp only [List.count_append] at small
  have cm := List.count_pos_iff.mpr hc
  have mm := List.count_pos_iff.mpr hm
  omega

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (light : ∀j,(innerBag (physicalBag h c m x w) [u,v,z].toFinset).count (side u.val v.val z.val j)<4)
    (j : Fin 3) : (endpoints (physicalBag h c m x w)).count (OrdinaryExteriorTriangleQuotaPrice.city u.val v.val z.val j)=8 := by
  have deg := physical_external h c m x w [u,v,z] hr (matching_external h c m x w u v z hr light)
  fin_cases j
  · exact deg u (by simp)
  · exact deg v (by simp)
  · exact deg z (by simp)

end OrdinaryExteriorUnmarkedDegree
#print axioms OrdinaryExteriorUnmarkedDegree.matching_external
#print axioms OrdinaryExteriorUnmarkedDegree.physical
