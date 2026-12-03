import OrdinaryExteriorPieces
import OrdinaryExteriorThroughPorts

/-! Assemble a separate forest within each block and colour. The price
comparison and the available ends can both be proved block by block. -/
namespace OrdinaryExteriorBlockPieces
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryTriangleQuotient (Peel project)
open OrdinaryExteriorThroughAlgorithm (idOf)
open OrdinaryExteriorThroughPorts (pins pin_mem)
open OrdinaryTwoColors (available)
open OrdinaryUncoveredRimSource (innerBag)
open private transpose from OrdinaryTightRainbowGlue
open private walk_inside from OrdinaryGlobalForests
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

abbrev Rows (n : Nat) := Finset (Fin n) → Fin 5 → Forest

structure Local (w : Weights) (H : List Edge) (U : Finset (Fin n)) (rows : Fin 5 → Forest)
    (ext : OrdinaryExteriorPieces.Links) : Prop where
  spans : ∀i,(cities (rows i)).Perm (towns U)
  pay : edgeWeight w (innerBag H U) ≤ edgeWeight w ((List.finRange 5).flatMap (fun i => classEdges (rows i)))
  free : ∀i,∀q∈pins U (ext i),available (rows i) q

def base (B : Family n) (rows : Rows n) (i : Fin 5) : Forest := (blockList n B).flatMap (fun U => rows U i)

def solve (w : Weights) (B : Family n) (rows : Rows n) (ext : OrdinaryExteriorPieces.Links) : Tour (List.range n) :=
  OrdinaryExteriorPieces.solve w (List.range n) (base B rows) ext

private theorem all_cities (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U) :
    (B.toList.flatMap towns).Perm (List.range n) := by
  have full : outsideCities B.toList=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    let i : Fin n := ⟨v,List.mem_range.mp hv⟩
    obtain ⟨U,hU,hu⟩ := cover i
    have contains : v∈B.toList.flatMap towns := List.mem_flatMap.mpr
      ⟨U,mem_toList.mpr hU,(towns_mem U v).mpr (mem_image.mpr ⟨i,hu,rfl⟩)⟩
    simp [contains]
  simpa only [full,List.append_nil] using span_towns B.toList (OrdinaryTightKitePartition.disjoint_list B sep)

private theorem edge_ends (f : Forest) (e : Edge) (he : e∈classEdges f) :
    e.1∈cities f ∧ e.2∈cities f := by
  obtain ⟨p,hp,atP⟩ := List.mem_flatMap.mp he
  have inPath : e.1∈p.vertices ∧ e.2∈p.vertices := by
    cases p with
    | single => contradiction
    | chain a xs z => exact walk_inside a z xs e atP
  exact ⟨List.mem_flatMap.mpr ⟨p,hp,inPath.1⟩,List.mem_flatMap.mpr ⟨p,hp,inPath.2⟩⟩

/-- Local city lists cover the global city list once. The counted crossing
copies and the exposed local endpoints are sufficient to run the splicer. -/
theorem geometry (w : Weights) (H : List Edge) (B : Family n) (rows : Rows n) (ext : OrdinaryExteriorPieces.Links)
    (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U) (inhabited : ∀U∈B,U.Nonempty)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (fresh : ∀i,(endpoints (ext i)).Nodup) (peel : ∀i,Peel ((ext i).map (project (idOf B))))
    (localRows : ∀U∈B,Local w H U (rows U) ext) :
    OrdinaryExteriorPieces.Geometry (List.range n) (idOf B) (base B rows) ext := by
  have ord := blockList_perm B sep cover inhabited
  have listed (U) (hu : U∈B) := ord.mem_iff.mpr (mem_toList.mpr hu)
  have ends (i : Fin 5) (e : Edge) (he : e∈ext i) := owner_cross B sep e (of_decide_eq_true (List.mem_filter.mp
    (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2)
  refine ⟨?_,?_,?_,fresh,?_,peel⟩
  · intro i
    have spans := (List.Perm.flatMap_left (blockList n B) (fun U hu =>
      (localRows U (mem_toList.mp (ord.mem_iff.mp hu))).spans i)).trans ((ord.flatMap_right towns).trans (all_cities B sep cover))
    simpa only [base,cities,List.flatMap_assoc] using spans
  · intro i d hd
    unfold base classEdges at hd
    rw [List.flatMap_assoc] at hd
    obtain ⟨U,hU,hd⟩ := List.mem_flatMap.mp hd
    have inB := mem_toList.mp (ord.mem_iff.mp hU)
    have pts := edge_ends (rows U i) d hd
    have span := (localRows U inB).spans i
    have same := (owner_of B sep U inB ((towns_mem ..).mp (span.mem_iff.mp pts.1))).trans
      (owner_of B sep U inB ((towns_mem ..).mp (span.mem_iff.mp pts.2))).symm
    exact congrArg (fun A => (blockList n B).indexOf A) same
  · intro i e he
    have both := ends i e he
    exact fun eq => both.2.2.1 ((List.indexOf_inj (listed _ both.1) (listed _ both.2.1)).mp eq)
  · intro i v hv
    obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp hv
    have both := ends i e he
    have get (U : Finset (Fin n)) (inB : U∈B) (atU : v∈labels U) (incident : v=e.1 ∨ v=e.2) :
        available (base B rows i) v := by
      have here := (localRows U inB).free i v ((pin_mem U (ext i) v).mpr ⟨atU,e,he,incident⟩)
      obtain ⟨p,hp,ready⟩ := here
      exact ⟨p,List.mem_flatMap.mpr ⟨U,listed U inB,hp⟩,ready⟩
    rcases (by simpa using hv : v=e.1 ∨ v=e.2) with rfl|rfl
    · exact get _ both.1 both.2.2.2.1 (.inl rfl)
    · exact get _ both.2.1 both.2.2.2.2 (.inr rfl)

/-- Keep all original crossing prices and sum the five internal prices
at each block. This comparison precedes every splice. -/
theorem account (w : Weights) (H : List Edge) (B : Family n) (rows : Rows n) (ext : OrdinaryExteriorPieces.Links)
    (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U) (inhabited : ∀U∈B,U.Nonempty)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (localRows : ∀U∈B,Local w H U (rows U) ext)
    (shape : ∀e∈H,e.1<e.2 ∧ e.2<n) :
    edgeWeight w H≤edgeWeight w (OrdinaryExteriorPieces.bag (base B rows) ext) := by
  let ids := List.finRange 5
  let blocks := blockList n B
  let es := connecting B H
  let localBag (U : Finset (Fin n)) := ids.flatMap (fun i => classEdges (rows U i))
  have ord := blockList_perm B sep cover inhabited
  have normalized (i : Fin 5) : (ext i).map OrdinaryExchangeRuns.canonical=ext i := by
    conv_rhs => rw [←List.map_id (ext i)]
    apply List.map_congr_left
    intro e he
    have ok := (shape e (List.mem_filter.mp (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).1).1
    exact Prod.ext (Nat.min_eq_left ok.le) (Nat.max_eq_right ok.le)
  have inner : (ids.flatMap (fun i => classEdges (base B rows i))).Perm (B.toList.flatMap localBag) := by
    apply List.Perm.trans _ (ord.flatMap_right localBag)
    simpa only [classEdges,base,List.flatMap_assoc,blocks,localBag] using
      transpose blocks ids (fun U i => classEdges (rows U i))
  have grouped : (OrdinaryExteriorPieces.bag (base B rows) ext).Perm (es++B.toList.flatMap localBag) := by
    unfold OrdinaryExteriorPieces.bag
    simp only [normalized]
    exact (List.flatMap_append_perm ids ext (fun i => classEdges (base B rows i))).symm.trans (bill.append inner)
  have source := ((merge_bags B.toList (OrdinaryTightKitePartition.disjoint_list B sep) H).append_left es).trans
    (OrdinaryTightKitePartition.split B H cover (fun e he => ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩))
  let price (e : Edge) := w e.1 e.2
  change total price H≤total price _
  rw [←total_perm price source,total_perm price grouped,total_append,total_append]
  exact add_le_add_left (OrdinaryChordCreditChoice.weight_flat B.toList _ _ w (fun U hU => (localRows U (mem_toList.mp hU)).pay)) _

theorem four_fifths (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (B : Family n) (rows : Rows n) (ext : OrdinaryExteriorPieces.Links)
    (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U) (inhabited : ∀U∈B,U.Nonempty)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (fresh : ∀i,(endpoints (ext i)).Nodup) (peel : ∀i,Peel ((ext i).map (project (idOf B))))
    (localRows : ∀U∈B,Local w (physicalBag h c m x w) U (rows U) ext)
    (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w (solve w B rows ext).val :=
  OrdinaryExteriorPieces.weighted h c m x w (idOf B) (base B rows) ext
    (geometry w _ B rows ext sep cover inhabited bill fresh peel localRows) even sym nn co mo xo
    (account w _ B rows ext sep cover inhabited bill localRows (source_facts h c m x w).1)

end OrdinaryExteriorBlockPieces
#print axioms OrdinaryExteriorBlockPieces.geometry
#print axioms OrdinaryExteriorBlockPieces.account
#print axioms OrdinaryExteriorBlockPieces.four_fifths
