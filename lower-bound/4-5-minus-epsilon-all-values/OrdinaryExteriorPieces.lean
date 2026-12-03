import OrdinaryTightKiteGuarantee
import OrdinaryTriangleQuotient

/-! Complete five forests of local pieces using ordered connections between
blocks. A block can contain several paths of the same colour, so three
external connections to the same block can use different path components. -/
namespace OrdinaryExteriorPieces
open OrdinaryColors OrdinaryTriangleQuotient OrdinaryTwoColors OrdinaryExchangeRuns
  OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceOrientation OrdinaryTightKiteGuarantee PathSplice TourAlgorithm

abbrev Bases := Fin 5 → Forest
abbrev Links := Fin 5 → List Edge

structure Geometry (vs : List Nat) (owner : Nat → Nat) (base : Bases) (ext : Links) : Prop where
  spans : ∀i,(cities (base i)).Perm vs
  internal : ∀i,∀e∈classEdges (base i),owner e.1=owner e.2
  crossing : ∀i,∀e∈ext i,owner e.1≠owner e.2
  fresh : ∀i,(endpoints (ext i)).Nodup
  free : ∀i,∀v∈endpoints (ext i),available (base i) v
  peel : ∀i,Peel ((ext i).map (project owner))

def forests (base : Bases) (ext : Links) : List Forest :=
  List.ofFn (fun i => liftForest (base i) (ext i))

/-- Every chosen occurrence before splicing, including repeated city
pairs. The splicer stores undirected edges in canonical orientation. -/
def bag (base : Bases) (ext : Links) : List Edge :=
  (List.finRange 5).flatMap (fun i => (ext i).map canonical ++ classEdges (base i))

/-- The city order serves as a valid fallback for arbitrary input pieces.
Under Geometry the forest completion itself is always a permutation. -/
def solve (w : Weights) (vs : List Nat) (base : Bases) (ext : Links) : Tour vs :=
  let t := finish w vs (forests base ext)
  if ok : t.Perm vs then ⟨t,ok⟩ else ⟨vs,.refl _⟩

theorem assembled (vs : List Nat) (owner : Nat → Nat) (base : Bases) (ext : Links)
    (geom : Geometry vs owner base ext) :
    (∀f∈forests base ext,(cities f).Perm vs) ∧
      ((forests base ext).flatMap classEdges).Perm (bag base ext) := by
  have localLift (i : Fin 5) := lift_forest owner (base i) (ext i) (geom.internal i) (geom.crossing i)
    (geom.fresh i) (geom.free i) (geom.peel i)
  constructor
  · exact List.forall_mem_ofFn_iff.mpr (fun i => (localLift i).1.trans (geom.spans i))
  · unfold forests bag
    rw [List.ofFn_eq_map,List.flatMap_map]
    exact List.Perm.flatMap_left _ (fun i _ => (localLift i).2.1)

/-- Five assembled forests pay for all occurrences listed before lifting. -/
theorem charge (w : Weights) (vs : List Nat) (owner : Nat → Nat) (base : Bases) (ext : Links)
    (geom : Geometry vs owner base ext) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v) :
    edgeWeight w (bag base ext)≤5*cycleCost w (solve w vs base ext).val := by
  obtain ⟨spans,account⟩ := assembled vs owner base ext geom
  have ok := finish_tour w vs (forests base ext) spans
  have bound := all_charge w sym nn vs (forests base ext)
  have len : (forests base ext).length=5 := List.length_ofFn _
  rw [len] at bound
  unfold solve
  dsimp only
  rw [dif_pos ok]
  exact (total_perm (fun e : Edge => w e.1 e.2) account).symm.le.trans bound

variable {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
  (x : Third (relaxed h c m)) (w : Weights) (owner : Nat → Nat) (base : Bases) (ext : Links)
  (geom : Geometry (List.range n) owner base ext) (even : n%2=0)
  (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
  (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
include geom even sym nn co mo xo

theorem weighted (pay : edgeWeight w (physicalBag h c m x w)≤edgeWeight w (bag base ext)) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w (solve w (List.range n) base ext).val :=
  (source_weight h c m x w even sym co mo xo).trans (pay.trans (charge w (List.range n) owner base ext geom sym nn))

theorem exact_source (copies : (bag base ext).Perm (physicalBag h c m x w)) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w (solve w (List.range n) base ext).val :=
  weighted h c m x w owner base ext geom even sym nn co mo xo (total_perm (fun e : Edge => w e.1 e.2) copies).symm.le

end OrdinaryExteriorPieces
#print axioms OrdinaryExteriorPieces.assembled
#print axioms OrdinaryExteriorPieces.charge
#print axioms OrdinaryExteriorPieces.weighted
#print axioms OrdinaryExteriorPieces.exact_source
