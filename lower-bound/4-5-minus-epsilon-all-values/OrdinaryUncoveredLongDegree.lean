import OrdinaryUncoveredRimSource

/-! Initial cycles of length at least five are disjoint from every marked
gadget. At each of their cities the full physical source has degree eight. -/
namespace OrdinaryUncoveredLongDegree
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm Finset

attribute [local instance 2000] instBEqOfDecidableEq

private theorem same_row {A : Type} [DecidableEq A] (rs : List (List A)) (nd : rs.flatten.Nodup)
    {r t : List A} (hr : r∈rs) (ht : t∈rs) (v : A) (vr : v∈r) (vt : v∈t) : t=r := by
  by_contra diff
  have pm := List.perm_cons_erase hr
  have rest : t∈rs.erase r := (List.mem_cons.mp (pm.mem_iff.mp ht)).resolve_left diff
  have both : (r++(rs.erase r).flatten).Nodup := by
    simpa only [List.flatMap_id,List.flatten_cons] using
      (pm.flatMap_right id).nodup_iff.mp (by simpa only [List.flatMap_id] using nd)
  exact List.disjoint_left.mp (List.disjoint_of_nodup_append both) vr (List.mem_flatten.mpr ⟨t,rest,vt⟩)

theorem physical {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (r : List (Fin n)) (hr : r∈cyclesOf c)
    (long : 5≤r.length) (v : Fin n) (vr : v∈r) : (endpoints (physicalBag h c m x w)).count v.val=8 := by
  let d := relaxed h c m; let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag d (chosen x) C M w
  have same : align M r=r := by
    match r with
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at long
    | _::_::_::_::_::_ => rfl
  have mem : r∈d.cycles := List.mem_map.mpr ⟨r,hr,same⟩
  have outside (i : K d) : v∉OrdinarySourceCutBalance.body d i := by
    intro hit
    have eq := same_row d.cycles d.unique mem (List.get_mem ..) v vr (List.mem_toFinset.mp hit)
    have small := i.property.2
    rw [eq] at small
    omega
  have dr : (endpoints R).count v.val=2 := by
    unfold R heavyBag heavier; dsimp only; split
    · exact OrdinarySourceCutBalance.outside_degree d (chosen x) (projection x) true v outside
    · exact OrdinarySourceCutBalance.outside_degree d (chosen x) (projection x) false v outside
  have degree {k : Nat} (p : First n k) : (endpoints (edgeList (chosen p))).count v.val=k := by
    rw [selected_degree _ (projection p),List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr v.isLt),Nat.mul_one]
  change (endpoints (C++C++M++M++R)).count v.val=8
  have app (a b : List Edge) : (endpoints (a++b)).count v.val=(endpoints a).count v.val+(endpoints b).count v.val := by simp [endpoints]
  simp only [app,dr,show (endpoints C).count v.val=2 from degree c,show (endpoints M).count v.val=1 from degree m]

end OrdinaryUncoveredLongDegree
#print axioms OrdinaryUncoveredLongDegree.physical
