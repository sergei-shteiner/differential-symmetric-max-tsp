import OrdinaryTransferMoves
import OrdinaryUncoveredRimPaths
import OrdinaryExchangeLocalSwitch

/-! Read a cyclic batch transfer atEdge an actual list of cities. Removing its
chosen links leaves spanning paths, and every batch centre is an available
endpoint of those paths. -/
namespace OrdinaryTransferRows
open OrdinaryColors OrdinaryTransferMoves OrdinaryTwoColors OrdinaryGlobalForests PathSplice
open OrdinaryExchangeRuns (canonical)
open private canon_endpoints endpoints_nodup_edges from OrdinaryInitialOptimizationFactor

private theorem walk_next (a z : Nat) (xs : List Nat) (j : Fin (a::xs).length) :
    let r:=a::xs
    edge (r.get j) (if h : j.val+1<r.length then r.get ⟨j.val+1,h⟩ else z)∈walkEdges a xs z := by
  induction xs generalizing a with
  | nil => have val : j.val=0 := by have small : j.val<1 := j.isLt; omega
           simp [walkEdges,val,List.get_eq_getElem]
  | cons b xs ih =>
    rcases j with ⟨i,hi⟩
    cases i with
    | zero => simp [walkEdges,List.get_eq_getElem]
    | succ i =>
      have small : i<(b::xs).length := by simpa using hi
      have tail := ih b ⟨i,small⟩
      apply List.mem_cons_of_mem _
      simpa [List.get_eq_getElem,Nat.add_assoc] using tail

private theorem rim_after (r : List Nat) (j : Fin r.length) :
    edge (r.get j) (r.get (after j))∈circuit r := by
  cases r with
  | nil => exact Fin.elim0 j
  | cons a xs =>
    have step := walk_next a a xs j
    by_cases seam : j.val+1=(a::xs).length
    · simpa [after,seam,show ¬j.val+1<(a::xs).length by omega,List.get_eq_getElem,circuit] using step
    · have lt : j.val+1<(a::xs).length := by have := j.isLt; omega
      have short : j.val<xs.length := by simpa using lt
      simpa [after,circuit,List.get_eq_getElem,short,Nat.ne_of_lt short] using step

private theorem rim_before (r : List Nat) (j : Fin r.length) :
    edge (r.get j) (r.get (before j))∈circuit r := by
  have back : after (before j)=j := by
    apply Fin.ext; simp only [before,after]; split_ifs <;> omega
  simpa only [back,edge,Nat.min_comm (r.get (before j)),Nat.max_comm (r.get (before j))] using rim_after r (before j)

/-- Find a transferred gap, open the row there, then split at all the
remaining requested sides. -/
def residual (r : List Nat) (links : List Edge) : Forest :=
  let off:=links.map canonical
  match (cuts r).find? (fun g => decide (canonical g.link∈off)) with
  | none => []
  | some g => OrdinaryExchangeLocalSwitch.cut (fun e => decide (e∉off)) [g.path]

private theorem residual_spec (r : List Nat) (links : List Edge) (simple : r.Nodup) (size : 3≤r.length)
    (nd : (links.map canonical).Nodup) (nonempty : links≠[]) (inside : links.map canonical ⊆ circuit r) :
    (cities (residual r links)).Perm r ∧
    (classEdges (residual r links) ++ links.map canonical).Perm (circuit r) := by
  let off:=links.map canonical
  have key : ∃g∈cuts r,canonical g.link∈off := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil links nonempty
    have atEdge : canonical e∈off := List.mem_map.mpr ⟨e,he,rfl⟩
    have member := inside atEdge
    rw [←OrdinaryUncoveredRimPaths.cuts_keys r (by omega)] at member
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp member; exact ⟨g,hg,eq ▸ atEdge⟩
  let test:=fun g : Gap => decide (canonical g.link∈off)
  have foundSome := List.find?_isSome.mpr (by obtain ⟨g,hg,mem⟩ := key; exact ⟨g,hg,decide_eq_true mem⟩ : ∃g∈cuts r,test g=true)
  cases found : (cuts r).find? test with
  | none => simp [found] at foundSome
  | some g =>
    have hg := List.mem_of_find?_eq_some found
    have marked := of_decide_eq_true (List.find?_some (p:=test) found)
    obtain ⟨cv,ce⟩ := cuts_spec hg
    let keep:=fun e : Edge => decide (e∉off)
    obtain ⟨vs,bag⟩ := OrdinaryExchangeLocalSwitch.cut_spec keep [g.path]
    have eq : residual r links=OrdinaryExchangeLocalSwitch.cut keep [g.path] := by
      change (match (cuts r).find? test with | none => [] | some h => OrdinaryExchangeLocalSwitch.cut keep [h.path])=_
      rw [found]
    rw [eq,vs,bag]; constructor
    · simpa [cities] using cv
    · have kept := ce.filter keep
      have no : keep (canonical g.link)=false := decide_eq_false (fun h => h marked)
      simp only [List.filter_cons,no,Bool.false_eq_true,ite_false] at kept
      have rest : off.Perm ((circuit r).filter (fun e => !keep e)) := by
        apply (List.perm_ext_iff_of_nodup nd ((OrdinaryCoverTour.simple_cycle r simple size).filter _)).mpr
        intro e
        simp only [List.mem_filter,Bool.not_eq_true',keep,decide_eq_false_iff_not,not_not]
        exact ⟨fun h => ⟨inside h,h⟩,And.right⟩
      exact (by simpa [classEdges] using (kept.append rest).trans (List.filter_append_perm keep (circuit r)))

structure Split (f : Forest) (r : List Nat) (centers : List Nat) (m : Move) : Prop where
  cities_perm : (cities m.out).Perm (cities f)
  red : (classEdges m.out).Perm (m.links.map canonical ++ classEdges f)
  blue_cities : (cities (residual r m.links)).Perm r
  blue : (classEdges (residual r m.links) ++ m.links.map canonical).Perm (circuit r)
  opened : ∀v∈centers,available (residual r m.links) v
  old : ∀v,v∉r → available f v → available m.out v

def centers (r : List Nat) (size : 3≤r.length) (i : Fin 5) := (batch size i).map r.get

def step (f : Forest) (r : List Nat) (i : Fin 5) : Move :=
  if h : 3≤r.length then ((run f ((batch h i).map (triple r.get))).getD ⟨f,[]⟩) else ⟨f,[]⟩

theorem step_spec (f : Forest) (r : List Nat) (i : Fin 5) (size : 3≤r.length) (simple : r.Nodup)
    (avail : ∀v∈r,available f v) : Split f r (centers r size i) (step f r i) := by
  obtain ⟨m,ok,h⟩ := local_move f r.get size (List.nodup_iff_injective_get.mp simple) (fun j => avail _ (List.get_mem ..)) i
  have eq : step f r i=m := by simp [step,size,ok]
  rw [eq]
  have support (d) (hd : d∈m.links) : canonical d ∈circuit r ∧ d.1∈r ∧ d.2∈r := by
    obtain ⟨t,ht,atFirst,atOther⟩ := h.legal _ hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    obtain l|q := atOther
    · simpa [triple] using (show canonical d∈circuit r ∧ d.1∈r ∧ d.2∈r from
        by rw [show canonical d=edge d.1 d.2 from rfl,atFirst,l]; exact ⟨rim_before r j,List.get_mem ..,List.get_mem ..⟩)
    · rw [show canonical d=edge d.1 d.2 from rfl,atFirst,q]; exact ⟨rim_after r j,List.get_mem ..,List.get_mem ..⟩
  have cent := h.centers
  change m.links.map Prod.fst=((batch size i).map (triple r.get)).map Triple.city at cent
  have non : m.links≠[] := by
    intro empty; rw [empty,List.map_nil] at cent
    exact nonempty size i (by simpa using cent.symm)
  have canPorts := canon_endpoints m.links
  have nd := endpoints_nodup_edges (canPorts.nodup_iff.mpr h.ports)
  obtain ⟨span,bill⟩ := residual_spec r m.links simple size nd non (fun x mem => by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem; exact (support e he).1)
  refine ⟨h.cities_perm,h.edges_perm,span,bill,?_,?_⟩
  · intro v hv
    have hm : v∈m.links.map Prod.fst := by simpa [cent,centers,triple,List.map_map,Function.comp_def] using hv
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hm
    have atEdge : v∈endpoints m.links := List.mem_flatMap.mpr ⟨d,hd,by simp [eq]⟩
    have memR := (support _ hd).2.1; rw [eq] at memR
    apply OrdinaryExchangeLocalSwitch.available_of_degree (span.mem_iff.mpr memR)
    have dgr := (bill.flatMap_right (fun e => [e.1,e.2])).count_eq v
    change (endpoints (classEdges (residual r m.links)++m.links.map canonical)).count _=(endpoints (circuit r)).count _ at dgr
    have two := OrdinaryInitialOptimization.cover_incidence [r] v
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil,List.count_eq_one_of_mem simple memR] at two
    have positive := List.count_pos_iff.mpr (canPorts.mem_iff.mpr atEdge)
    simp only [endpoints,List.flatMap_append,List.count_append] at dgr
    change (endpoints (classEdges (residual r m.links))).count v≤1
    change (endpoints (classEdges (residual r m.links))).count v+(endpoints (m.links.map canonical)).count v=(endpoints (circuit r)).count v at dgr
    change 0<(endpoints (m.links.map canonical)).count v at positive
    change (endpoints (circuit r)).count v=2*1 at two
    omega
  · intro v out free
    apply h.preserve v _ free
    intro hit; obtain ⟨e,he,loc⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,l,q⟩ := support e he
    exact out (by rcases (by simpa using loc : v=e.1 ∨ v=e.2) with rfl|rfl <;> assumption)

end OrdinaryTransferRows
#print axioms OrdinaryTransferRows.step_spec
