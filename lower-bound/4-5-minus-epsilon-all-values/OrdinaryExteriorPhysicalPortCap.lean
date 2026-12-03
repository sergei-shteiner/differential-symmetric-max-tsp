import OrdinaryExteriorMixedGroups
import OrdinaryExteriorTreeDegree
import OrdinaryRainbowTriangleSwap

/-! On the partition into initial cycles only ordinary relaxed-cover edges
and two copies of the unit factor can contribute exterior incidences. -/
namespace OrdinaryExteriorPhysicalPortCap
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm Finset
open OrdinaryCoverOutput OrdinaryCoverCatalogue OrdinaryCoverGraph OrdinaryCoverAssembly
  OrdinaryBalancedCityDegree OrdinaryBalancedRounding OrdinarySourceCutCover
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryExteriorThroughPorts (pins pins_length)
open OrdinaryExteriorTriangleGroups (groupAt)
open OrdinaryUncoveredRimSource (innerBag)
open private aligned_perm from OrdinaryRelaxedCover
open private local_iff from OrdinarySourceCutCover
open private plain_degree from OrdinaryBalancedCityDegree
open private representative first_mem from OrdinaryExteriorMixedGroups
open private labels_unique from OrdinaryTightRainbowExternal
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
variable {n : Nat}
set_option maxHeartbeats 1300000

private theorem cat (B : Family n) (xs ys : List Edge) :
    connecting B (xs++ys)=connecting B xs++connecting B ys := List.filter_append _ _

/-- All crossings come from the selected matching and the ordinary edges of
the relaxed cover. This equality preserves their order and multiplicity. -/
theorem crossing_source (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) :
    let B:=family (cyclesOf c); let d:=relaxed h c m
    let M:=connecting B (edgeList (chosen m))
    connecting B (physicalBag h c m x w)=M++M++connecting B (plainBag (plain d) (plains d) (chosen x)) := by
  let B:=family (cyclesOf c); let d:=relaxed h c m; let X:=chosen x
  let C:=edgeList (chosen c); let M:=edgeList (chosen m)
  have shut (es : List Edge) (inside : ∀e∈es,∃U∈B,OrdinarySourceTightQuotient.inside U e) :
      connecting B es=[] := List.filter_eq_nil_iff.mpr (fun e he hc => (of_decide_eq_true hc : crosses B e).2 (inside e he))
  have noC : connecting B C=[] := by
    apply shut
    intro e he
    obtain ⟨r,hr,inR⟩ := List.mem_flatMap.mp ((cyclesOf_edges c).mem_iff.mpr he)
    have pts := OrdinaryRainbowTriangleSwap.ports_of_edge inR
    have lab (v : Nat) (hv : v∈r.map Fin.val) : v∈labels r.toFinset := by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
      exact mem_image.mpr ⟨t,List.mem_toFinset.mpr ht,rfl⟩
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem List.toFinset hr),lab _ pts.1,lab _ pts.2⟩
  have noK (part : K d → List (Fin 6)) (live : ∀i,∀e∈part i,e.val<(OrdinaryCoverGadgets.edges (shape d i)).length) :
      connecting B (kiteBag (shape d) (city d) (indices d) part)=[] := by
    apply shut
    intro t ht
    obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    have hit := (local_iff d i i e (live i e he)).mpr rfl
    have inCs : d.cycles.get i.val∈(cyclesOf c).map (align M) := List.get_mem ..
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp inCs
    have sets : (d.cycles.get i.val).toFinset=r.toFinset := by
      rw [←eq]; ext a; exact List.mem_toFinset.trans ((aligned_perm M r).mem_iff.trans List.mem_toFinset.symm)
    change _∈labels (d.cycles.get i.val).toFinset ∧ _∈labels (d.cycles.get i.val).toFinset at hit
    rw [sets] at hit
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem List.toFinset hr),hit⟩
  let ordinary:=plainBag (plain d) (plains d) X
  have rounded (b : Bool) : let o := OrdinaryBalancedCityDegree.rounded d X C M []
      connecting B (o.whole++if b then o.leftHalves else o.rightHalves)=connecting B ordinary := by
    let Z := fun i : K d => OrdinaryCoverAssembly.restrict X (some i)
    let ws := fun i : K d => OrdinaryCoverDecode.whole (shape d i) (Z i)
    let ps := fun i : K d => roundedPart (shape d i) (Z i) b
    have cw := noK ws (fun i e he => live_ids _ _ b e (List.mem_append_left _ he))
    have cp := noK ps (fun i e he => live_ids _ _ b e (List.mem_append_right _ he))
    have result : connecting B ((ordinary++kiteBag (shape d) (city d) (indices d) ws)++
        kiteBag (shape d) (city d) (indices d) ps)=connecting B ordinary := by
      rw [cat,cat,cw,cp]; simp
    cases b <;> exact result
  have noR : connecting B (heavyBag d X C M w)=connecting B ordinary := by
    unfold heavyBag heavier; dsimp only; split
    · exact rounded true
    · exact rounded false
  change connecting B (C++C++M++M++heavyBag d X C M w)=_
  rw [cat,cat,cat,cat,noR,noC]; simp

/-- In the relaxed cover a physical city's ordinary edges use at most two
units of the prescribed degree before the gadget incidences are included. -/
theorem plain_two (d : Data n) (X : TagSet d) (ok : OrdinaryDual.Feasible (network d) (required d) X) (v : Fin n) :
    (endpoints (plainBag (plain d) (plains d) X)).count v.val≤2 := by
  have hd := plain_degree d X v
  change (endpoints _).count v.val=_ at hd
  rw [hd]
  have balance := (OrdinaryRelaxedCover.valid d X ok).1 v
  omega

private theorem cut_le (B : Family n) (xs : List Edge) (a : Nat) :
    (endpoints (connecting B xs)).count a≤(endpoints xs).count a := by
  induction xs with
  | nil => exact le_rfl
  | cons e es ih =>
    have plus (ts : List Edge) : (endpoints (e::ts)).count a=[e.1,e.2].count a+(endpoints ts).count a :=
      List.count_append _ _ _
    change (endpoints ((e::es).filter _)).count a≤_
    rw [List.filter_cons,plus]; split
    · rw [plus]; exact Nat.add_le_add_left ih _
    · exact ih.trans (Nat.le_add_left _ _)

/-- Two matching copies can reach a singleton group. Neither can reach
a port whose matching partner already lies in the same initial block. -/
theorem city_cap (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (v : Fin n) :
    let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
    (endpoints es).count v.val≤4 ∧
      (∀U∈B,∀f∈edgeList (chosen m),OrdinarySourceTightQuotient.inside U f →
        (v.val=f.1 ∨ v.val=f.2) → (endpoints es).count v.val≤2) := by
  let B:=family (cyclesOf c); let d:=relaxed h c m; let M:=edgeList (chosen m)
  let extM:=connecting B M; let extP:=connecting B (plainBag (plain d) (plains d) (chosen x))
  have plain := (cut_le B _ v.val).trans (plain_two d (chosen x) (projection x) v)
  have matched := cut_le B M v.val
  have one : (endpoints M).count v.val=1 := by
    rw [(projected_matching m).count_eq,List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr v.isLt)]
  change (endpoints extM).count v.val≤_ at matched
  rw [one] at matched
  change (endpoints extP).count v.val≤2 at plain
  have plus (xs ys : List Edge) : (endpoints (xs++ys)).count v.val=(endpoints xs).count v.val+(endpoints ys).count v.val := by simp [endpoints]
  dsimp only
  rw [crossing_source]
  change (endpoints (extM++extM++extP)).count v.val≤4 ∧ _
  constructor
  · simp only [plus]; omega
  · intro U hu f hf inside atF
    have none : v.val∉endpoints extM := by
      intro existsE
      obtain ⟨e,he,ends⟩ := List.mem_flatMap.mp existsE
      have atE : v.val=e.1 ∨ v.val=e.2 := by simpa using ends
      obtain ⟨inM,cross⟩ := List.mem_filter.mp he
      have eq := OrdinaryHallCoordinatedSource.matching_unique _ ((projected_matching m).nodup_iff.mpr (List.nodup_range n)) inM hf atE atF
      exact (of_decide_eq_true cross : crosses B e).2 ⟨U,hu,eq ▸ inside⟩
    have z := List.count_eq_zero.mpr none
    change (endpoints (extM++extM++extP)).count v.val≤2
    rw [plus,plus,z]; simpa using plain

private theorem relabel_one (xs : List Nat) (g : Nat → Nat) (y a : Nat)
    (only : ∀v∈xs,g v=y → v=a) : (xs.map g).count y≤xs.count a := by
  induction xs with
  | nil => exact le_rfl
  | cons v xs ih =>
    have next := ih (fun t ht => only t (.tail _ ht))
    by_cases hit : g v=y
    · have eq := only v (.head _) hit
      subst v; simp only [List.map_cons,List.count_cons,beq_iff_eq,hit,if_true]; omega
    · simp only [List.map_cons,List.count_cons,beq_iff_eq,hit,if_false]; omega

private theorem relabel_two (xs : List Nat) (g : Nat → Nat) (y a b : Nat)
    (only : ∀v∈xs,g v=y → v=a ∨ v=b) : (xs.map g).count y≤xs.count a+xs.count b := by
  induction xs with
  | nil => exact le_rfl
  | cons v xs ih =>
    have next := ih (fun t ht => only t (.tail _ ht))
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    by_cases hit : g v=y
    · rw [if_pos hit]; rcases only v (.head _) hit with rfl|rfl <;> simp only [if_true] <;> omega
    · rw [if_neg hit]; omega

/-- A representative occurs at most four times amongst all exterior ports
of a block. This includes the mixed grouping that collapses tight squares. -/
theorem group_cap (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m))
    (w : Weights) (U : Finset (Fin n)) (hu : U∈family (cyclesOf c)) (y : Nat) :
    let B:=family (cyclesOf c); let H:=physicalBag h c m x w
    ((pins U (connecting B H)).map (OrdinaryExteriorMixedGroups.group B H)).count y≤4 := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
  let ps:=pins U es; let g:=OrdinaryExteriorMixedGroups.group B H
  change (ps.map g).count y≤4
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have cov := (OrdinaryChordCreditGuarantee.partition c).2
  have inU (v : Nat) (hv : v∈ps) : v∈labels U := of_decide_eq_true (List.mem_filter.mp hv).2
  have bounds (v : Nat) (hv : v∈labels U) : v<n := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv; exact a.isLt
  have sub (v : Nat) : ps.count v≤(endpoints es).count v :=
    (List.filter_sublist (p:=fun t => decide (t∈labels U)) (l:=endpoints es)).subperm.count_le v
  by_cases sq : OrdinaryExteriorMixedGroups.square H U
  · have eq := OrdinaryExteriorPortBudget.external_eq B U hu sep cov H (fun e he =>
      have valid:=(source_facts h c m x w).1 e he
      ⟨lt_trans valid.1 valid.2,valid.2⟩)
    have lens := pins_length B U hu es (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
    have degree := OrdinarySourceTightBoundary.physical h c m x w U sq.2.2
    have size := sq.1
    change (U.card=2 ∧ _) ∨ (U.card=3 ∧ _) ∨ (U.card=4 ∧ boundary (labels U) H=2) at degree
    have two : boundary (labels U) H=2 := by rcases degree with h|h|h <;> omega
    have len : ps.length=2 := lens.trans (eq.trans two)
    have small := List.count_le_length (l:=ps.map g) (a:=y)
    simp only [List.length_map] at small
    omega
  have lab (v : Nat) (hv : v∈labels U) : g v=groupAt 4 B H v := by
    simp only [g,OrdinaryExteriorMixedGroups.group,representative,owner_of B sep U hu (OrdinaryExteriorTriangleGroups.in_block_at 4 B H sep U hu hv),if_neg sq]
  by_cases hit : ∃a∈ps,g a=y
  · obtain ⟨a,ha,ag⟩:=hit
    have a_in:=inU _ ha
    by_cases single : ∀t∈ps,g t=y → t=a
    · exact (relabel_one ps g y a single).trans ((sub a).trans (city_cap h c m x w ⟨a,bounds a a_in⟩).1)
    · push_neg at single
      obtain ⟨b,hb,bg,ba⟩:=single
      have pair (t : Nat) (ht : t∈ps) (tg : g t=y) : t=a ∨ U.card=3 ∧ ∃e,4≤(innerBag H U).count e ∧
          (t=e.1 ∨ t=e.2) ∧ (a=e.1 ∨ a=e.2) :=
        (OrdinaryExteriorTriangleGroups.group_eq_iff 4 le_rfl h c m x w B sep U hu t a (inU _ ht) a_in).mp
          ((lab t (inU _ ht)).symm.trans ((tg.trans ag.symm).trans (lab a a_in)))
      obtain ⟨_,f,many,_,atA⟩ := (pair b hb bg).resolve_left ba
      have fm := OrdinaryExteriorTriangleGroups.in_matching h c m x w U f many
      have fins : OrdinarySourceTightQuotient.inside U f := of_decide_eq_true
        (List.mem_filter.mp (List.count_pos_iff.mp (by omega : 0<(innerBag H U).count f))).2
      have each (q : Nat) (hqat : q=f.1 ∨ q=f.2) : ps.count q≤2 := by
        have hq := hqat.elim (fun h => h ▸ fins.1) (fun h => h ▸ fins.2)
        exact (sub q).trans ((city_cap h c m x w ⟨q,bounds _ hq⟩).2 U hu f fm fins hqat)
      apply (relabel_two ps g y f.1 f.2 ?_).trans (Nat.add_le_add (each _ (.inl rfl)) (each _ (.inr rfl)))
      intro t ht tg
      rcases pair t ht tg with rfl|⟨_,e,num,atT,shared⟩
      · exact atA
      · have em := OrdinaryExteriorTriangleGroups.in_matching h c m x w U e num
        have eq := OrdinaryHallCoordinatedSource.matching_unique _ ((projected_matching m).nodup_iff.mpr (List.nodup_range n)) em fm shared atA
        exact eq ▸ atT
  · have miss : y∉ps.map g := fun mem => hit (List.mem_map.mp mem)
    rw [List.count_eq_zero.mpr miss]; decide

/-- The same bound on the unfiltered exterior endpoint list: all members of
one group, including those from a tight square, lie in a single block. -/
theorem global (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights) (y : Nat) :
    let B:=family (cyclesOf c); let H:=physicalBag h c m x w
    ((endpoints (connecting B H)).map (OrdinaryExteriorMixedGroups.group B H)).count y≤4 := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
  let g:=OrdinaryExteriorMixedGroups.group B H
  change ((endpoints es).map g).count y≤4
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have here (v : Nat) (hv : v∈endpoints es) : ∃U∈B,v∈labels U ∧ g v∈labels U := by
    obtain ⟨e,he,both⟩:=List.mem_flatMap.mp hv
    have ends : v=e.1 ∨ v=e.2 := by simpa using both
    have cross : crosses B e := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨A,ha,D,hd,_,left,right,_⟩:=owners B sep e cross
    obtain ⟨U,hu,inc⟩ : ∃U∈B,v∈labels U :=
      ends.elim (fun p => ⟨A,ha,p ▸ left⟩) (fun p => ⟨D,hd,p ▸ right⟩)
    have rest := OrdinaryExteriorTriangleGroups.in_block_at 4 B H sep U hu inc
    refine ⟨U,hu,inc,?_⟩
    simp only [g,OrdinaryExteriorMixedGroups.group,representative,owner_of B sep U hu rest]
    split
    · rename_i tight
      exact first_mem U (Finset.card_pos.mp (by have sz:=tight.1; omega))
    · exact rest
  by_cases hit : ∃a∈endpoints es,g a=y
  · obtain ⟨a,ha,ag⟩:=hit
    obtain ⟨U,hu,_,grp⟩:=here _ ha
    have all (v : Nat) (hv : v∈endpoints es) (eq : g v=y) : v∈labels U := by
      obtain ⟨V,hV,inV,gv⟩:=here _ hv
      have same := labels_unique B sep hV hu (eq ▸ gv : y∈labels V) (ag ▸ grp : y∈labels U)
      exact same ▸ inV
    have keep (ls : List Nat) (sub : ls⊆endpoints es) : (ls.map g).count y =
        ((ls.filter (fun v => decide (v∈labels U))).map g).count y := by
      induction ls with
      | nil => rfl
      | cons v ls ih =>
        have tail := ih (fun q hq => sub (.tail _ hq))
        by_cases loc : v∈labels U
        · simp only [List.filter_cons,decide_eq_true_eq,loc,if_true,List.map_cons,List.count_cons,tail]
        · have miss : g v≠y := fun hv => loc (all v (sub (.head _)) hv)
          simp only [List.filter_cons,decide_eq_true_eq,loc,if_false,List.map_cons,List.count_cons,beq_iff_eq,miss,if_false,Nat.add_zero,tail]
    exact (keep _ (fun _ hx => hx)).le.trans (group_cap h c m x w U hu y)
  · rw [List.count_eq_zero.mpr (fun mem => hit (List.mem_map.mp mem))]; decide

open OrdinaryExteriorTreeDegree (incident site ID)

private theorem site_le {b : Nat} (es : List Edge) (p : Nat → Fin b) (g : Nat → Nat) (v : Fin b) (y : Nat) :
    ((incident es p v).filter (fun j => site es p g v j==y)).length≤((endpoints es).map g).count y := by
  let here (j : ID es) := decide (p es[j.val].1=v ∨ p es[j.val].2=v)
  let hit (j : ID es) := site es p g v j==y
  let pair (j : ID es) := [g es[j.val].1,g es[j.val].2]
  have count (xs : List (ID es)) :
      ((xs.filter here).filter hit).length≤(xs.flatMap pair).count y := by
    induction xs with
    | nil => exact le_rfl
    | cons j xs ih =>
      have add : (pair j++xs.flatMap pair).count y=(pair j).count y+(xs.flatMap pair).count y := List.count_append _ _ _
      rw [List.flatMap_cons,add]
      cases he : here j <;> simp only [List.filter_cons,he,Bool.false_eq_true,if_false,if_true]
      · omega
      · cases hj : hit j <;> simp only [hj,Bool.false_eq_true,if_false,if_true,List.length_cons]
        · omega
        · have eq : site es p g v j=y := beq_iff_eq.mp hj
          have pos : 0<(pair j).count y := List.count_pos_iff.mpr (by
            unfold OrdinaryExteriorTreeDegree.site at eq
            split at eq <;> simp [pair,eq])
          omega
  have ids : (List.finRange es.length).map es.get=es := by apply List.ext_getElem <;> simp
  have eq : ((List.finRange es.length).flatMap pair)=(endpoints es).map g := by
    conv_rhs => rw [←ids,endpoints,List.flatMap_map,List.map_flatMap]
    rfl
  change (((List.finRange es.length).filter here).filter hit).length≤_
  exact (count _).trans_eq (congrArg (fun ls => ls.count y) eq)

/-- Direct discharge of the group component of the tree and chart colourer's
degree caps. It is valid for any numerical labelling of the blocks. -/
theorem sites {b : Nat} (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m))
    (w : Weights) (p : Nat → Fin b) (v : Fin b) (y : Nat) :
    let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
    ((incident es p v).filter (fun j => site es p (OrdinaryExteriorMixedGroups.group B H) v j==y)).length≤4 :=
  (site_le _ p _ v y).trans (global h c m x w y)

end OrdinaryExteriorPhysicalPortCap
#print axioms OrdinaryExteriorPhysicalPortCap.crossing_source
#print axioms OrdinaryExteriorPhysicalPortCap.group_cap
#print axioms OrdinaryExteriorPhysicalPortCap.sites
