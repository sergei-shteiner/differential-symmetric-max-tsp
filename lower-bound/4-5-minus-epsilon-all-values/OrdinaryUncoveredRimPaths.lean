import OrdinaryUncoveredRimHall
import OrdinaryGlobalForests
import OrdinarySourcePhysicalDensity

/-! A local replacement for a covered tight block. An arbitrarily long
simple rim can carry at most five copies per side. The five paths expose
their prescribed endpoints, and contain every given edge occurrence. -/
namespace OrdinaryUncoveredRimPaths
open OrdinaryGlobalForests OrdinaryUncoveredRimHall OrdinaryColors OrdinaryTwoColors
  OrdinaryInitialOptimization PathSplice Finset
open OrdinaryExchangeRuns (canonical)
open private scanCuts from OrdinaryGlobalForests
open private closed_strict from OrdinaryInitialOptimizationFactor
open private indexed_count from OrdinarySourceOrientation
attribute [local instance 2000] instBEqOfDecidableEq
set_option maxHeartbeats 800000

private theorem scan_keys (z a : Nat) (pre xs : List Nat) :
    (scanCuts z a pre xs).map (fun g => canonical g.link)=walkEdges a xs z := by
  induction xs generalizing a pre with
  | nil => rfl
  | cons b bs ih =>
    change edge a b :: _ = edge a b :: _
    exact congrArg (List.cons _) (ih b (pre++[a]))

theorem cuts_keys (r : List Nat) (len : 2≤r.length) :
    (cuts r).map (fun g => canonical g.link)=circuit r := by
  match r with
  | [] | [_] => simp at len
  | z::a::xs =>
    change edge z a :: _ = edge z a :: _
    exact congrArg (List.cons _) (scan_keys z a [] xs)

private def five (es : List Edge) := es++es++es++es++es

private theorem incident_count (ls : List Edge) (strict : ∀e∈ls,e.1<e.2) (v : Nat) :
    (incident ls.get v).card=(endpoints ls).count v := by
  change (univ.filter (fun i : Fin ls.length => meets (ls.get i) v = true)).card = _
  rw [indexed_count ls (fun e => meets e v)]
  induction ls with
  | nil => rfl
  | cons e es ih =>
    have ne := strict e (.head _)
    have ih := ih (fun f hf => strict f (.tail _ hf))
    change ((e::es).filter _).length = (e.1::e.2::endpoints es).count v
    by_cases a : e.1=v <;> by_cases b : e.2=v <;>
      simp only [List.filter_cons,meets,Bool.or_eq_true,beq_iff_eq,List.count_cons,
        a,b,if_true,if_false,or_self,true_or,or_true,false_or,List.length_cons] at * <;> omega

private theorem spanCuts (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (H : List Edge) (support : H⊆circuit r) (cap : ∀e∈H,H.count e≤5) :
    (H++(five (circuit r)).diff H).Perm (five (circuit r)) := by
  apply List.subperm_append_diff_self_of_count_le
  intro e he
  have simple : (circuit r).Nodup := OrdinaryCoverTour.simple_cycle r nd len
  have mult := List.count_eq_one_of_mem simple (support he)
  simp only [five,List.count_append,mult]; exact cap e he

/-- All five paths use only rim sides. An actual side may be used more
often than requested when the block has fewer than 5(|r|-1) internal
copies. The side-by-side inequality preserves every nonnegative price. -/
theorem cut_paths (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (H : List Edge) (support : H⊆circuit r) (cap : ∀e∈H,H.count e≤5)
    (density : H.length≤5*(r.length-1)) (requested : Finset (Fin 5)) (site : Fin 5 → Nat)
    (location : ∀i∈requested,site i∈r)
    (degree : ∀i∈requested,load requested site (site i)+(endpoints H).count (site i)≤8) :
    ∃ row : Fin 5 → Path Nat, (∀i,row i∈(cuts r).map Gap.path) ∧ (∀i,(row i).vertices.Perm r) ∧
      H.Subperm ((List.finRange 5).flatMap (fun i => pathEdges (row i))) ∧
      ∀i∈requested,endpoint (site i) (row i) := by
  let rim := circuit r
  let spare := (five rim).diff H
  have budget := spanCuts r nd len H support cap
  change (H++spare).Perm (five rim) at budget
  have rimLen : rim.length=r.length := by simpa using cover_length [r]
  have spanned : spare ⊆ rim := by
    intro e he
    have m := budget.mem_iff.mp (List.mem_append_right H he)
    simpa [five] using m
  have amount := budget.length_eq
  simp only [five,List.length_append,rimLen] at amount
  have enough : 5≤spare.length := by omega
  have strict : ∀e∈spare,e.1<e.2 := fun e he => closed_strict r nd len e (spanned he)
  have room (i : Fin 5) (ri : i∈requested) :
      load requested site (site i)+2 ≤ (incident spare.get (site i)).card := by
    rw [incident_count spare strict]
    have hv := List.count_eq_one_of_mem nd (location i ri)
    have sides := cover_incidence [r] (site i)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil,hv] at sides
    change (endpoints rim).count (site i)=2*1 at sides
    have b := (budget.flatMap_right (fun e => [e.1,e.2])).count_eq (site i)
    change (endpoints (H++spare)).count _=(endpoints (five rim)).count _ at b
    have app (a b : List Edge) : endpoints (a++b)=endpoints a++endpoints b := List.flatMap_append ..
    simp only [five,app,List.count_append,sides] at b
    have d := degree i ri
    omega
  obtain ⟨pick,inj,hit⟩ := assign spare.get requested site (by simpa using enough) room
  have gap (i : Fin 5) : ∃g∈cuts r,canonical g.link=spare.get (pick i) := by
    apply List.mem_map.mp
    rw [cuts_keys r (by omega)]
    exact spanned (List.get_mem ..)
  choose gs valid key using gap
  let row i := (gs i).path
  refine ⟨row,fun i => List.mem_map.mpr ⟨gs i,valid i,rfl⟩,fun i => (cuts_spec (valid i)).1,?_,?_⟩
  · have keyBound : ((List.finRange 5).map (fun i => spare.get (pick i))).Subperm spare := by
      have sub := ((List.nodup_finRange _).map inj).subperm
        (show (List.finRange 5).map pick ⊆ List.finRange spare.length from fun j _ => List.mem_finRange j)
      obtain ⟨l,p,sl⟩ := sub
      exact ⟨l.map spare.get,by simpa [List.map_map,Function.comp_def] using p.map spare.get,
        by simpa only [List.finRange_map_get] using sl.map spare.get⟩
    have bill (e : Edge) (js : List (Fin 5)) :
        (js.map (fun i => spare.get (pick i))).count e +
        (js.flatMap (fun i => pathEdges (row i))).count e = js.length * rim.count e := by
      induction js with
      | nil => simp
      | cons i js ih =>
        have one := (cuts_spec (valid i)).2.count_eq e
        rw [key] at one
        change ((spare.get (pick i)) :: pathEdges (row i)).count e=rim.count e at one
        simp only [List.map_cons,List.flatMap_cons,List.count_cons,List.count_append,List.length_cons,
          Nat.succ_mul] at one ⊢
        omega
    apply List.subperm_ext_iff.mpr
    intro e _
    have a := budget.count_eq e
    have b := bill e (List.finRange 5)
    have d := keyBound.count_le e
    simp only [five,List.count_append,List.length_finRange] at a b
    omega
  · intro i ri
    have h := hit i ri
    rw [←key i] at h
    let g := gs i
    change meets (edge g.stop g.start) (site i)=true at h
    change site i=g.start ∨ site i=g.stop
    rcases Nat.le_total g.stop g.start with gs|sg
    · simp only [edge,Nat.min_eq_left gs,Nat.max_eq_right gs,meets,Bool.or_eq_true,beq_iff_eq] at h
      exact h.elim (fun t => .inr t.symm) (fun t => .inl t.symm)
    · simp only [edge,Nat.min_eq_right sg,Nat.max_eq_left sg,meets,Bool.or_eq_true,beq_iff_eq] at h
      exact h.imp Eq.symm Eq.symm

theorem paths (r : List Nat) (nd : r.Nodup) (len : 3≤r.length)
    (H : List Edge) (support : H⊆circuit r) (cap : ∀e∈H,H.count e≤5)
    (density : H.length≤5*(r.length-1)) (requested : Finset (Fin 5)) (site : Fin 5 → Nat)
    (location : ∀i∈requested,site i∈r)
    (degree : ∀i∈requested,load requested site (site i)+(endpoints H).count (site i)≤8) :
    ∃ row : Fin 5 → Path Nat, (∀i,(row i).vertices.Perm r) ∧
      H.Subperm ((List.finRange 5).flatMap (fun i => pathEdges (row i))) ∧
      ∀i∈requested,endpoint (site i) (row i) := by
  obtain ⟨f,_,rest⟩ := cut_paths r nd len H support cap density requested site location degree
  exact ⟨f,rest⟩

end OrdinaryUncoveredRimPaths
#print axioms OrdinaryUncoveredRimPaths.cuts_keys
#print axioms OrdinaryUncoveredRimPaths.cut_paths
#print axioms OrdinaryUncoveredRimPaths.paths
