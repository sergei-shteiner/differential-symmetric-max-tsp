import OrdinaryExteriorCityAlgorithm
import OrdinaryExteriorGroupPalette
import OrdinaryExteriorAllTriangles
import OrdinaryExteriorThroughSquare

/-! Paint the actual crossings after grouping the ends of a triangle
side with at least four occurrences. The five computed colour classes
are passed to the existing deterministic path selection and tour check. -/
namespace OrdinaryExteriorGroupAlgorithm
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorThroughAlgorithm (idOf tryPalette?)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open OrdinaryTriangleQuotient (project)
open OrdinaryExteriorTriangleGroups (groupAt in_block_at)
open private atBlock from OrdinaryExteriorTriangleGroups
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

def colors (B : Family n) (H : List Edge) : Palette :=
  OrdinaryExteriorGroupPalette.color (groupAt 4 B H) (idOf B) (connecting B H)

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) :=
  tryPalette? cs H w (colors (family cs) H)

@[noinline] private def tagged? (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (ts : List (Fin 5 × Edge)) := tryPalette? cs H w (links ts)

private def cached? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) :=
  let B:=family cs
  tagged? cs H w (OrdinaryExteriorGroupPalette.paint (groupAt 4 B H) (idOf B) (connecting B H))

@[csimp] private theorem raw_eq_cached : @raw? = @cached? := rfl

/-- The city group and its original city determine the same quotient node,
including at labels outside the family. -/
theorem coherent (k : Nat) (B : Family n) (H : List Edge) (sep : Separate B) (v : Nat) :
    idOf B (groupAt k B H v)=idOf B v := by
  by_cases inside : ∃U∈B,v∈labels U
  · obtain ⟨U,hu,hv⟩ := inside
    simp only [idOf,owner_of B sep U hu hv,owner_of B sep U hu (in_block_at k B H sep U hu hv)]
  · have empty : B.filter (fun U => v∈labels U)=∅ := eq_empty_of_forall_not_mem (fun U h =>
      inside ⟨U,(mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    have id : groupAt k B H v=v := by simp [groupAt,OrdinaryTightRainbowExternal.owner,empty,atBlock]
    rw [id]

/-- Load is measured after grouping physical end cities. An additional
parallel crossing of the same two groups allows two additional load units. -/
def Capacity (B : Family n) (H : List Edge) :=
  let es:=connecting B H; let proj:=project (groupAt 4 B H); let gs:=es.map proj
  ∀e∈es,OrdinaryExteriorCityPalette.load (idOf B) gs (proj e)≤11+2*OrdinaryExteriorGroupPalette.copies (proj e) gs

/-- Input data for the exact fifteen-occurrence square construction. -/
def SquareOK (U : Finset (Fin n)) (H : List Edge) (ext : Palette) :=
  ∃ (v : Fin 4 → Nat) (extra : List (Fin 6)) (i₀ : Fin 5),((List.finRange 4).map v).Perm (towns U) ∧
    extra.Nodup ∧ extra.length=3 ∧ (innerBag H U).Perm (OrdinaryExteriorThroughSquare.stock v extra) ∧
    ∀i,∀q∈pins U (ext i),i=i₀ ∧ (q=v 0 ∨ q=v 1)

/-- Local criteria on the very palette produced by this run. -/
def BlockOK (H : List Edge) (ext : Palette) (r : List (Fin n)) (w : Weights) : Prop :=
  OrdinaryExteriorCityAlgorithm.BlockOK H ext r w ∨ SquareOK r.toFinset H ext ∨ r.length=3

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

/-- Local payment for any exterior coloring that separates the same
triangle endpoints. The coloring may impose further constraints elsewhere. -/
theorem block_canPay (nn : ∀u v,0≤w u v) (r : List (Fin n)) (hr : r∈cyclesOf c) (B : Family n)
    (sep : Separate B) (cover : ∀v : Fin n,∃U∈B,v∈U) (hu : r.toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (fresh : ∀i,((endpoints (ext i)).map (groupAt 4 B (physicalBag h c m x w))).Nodup)
    (slots : ∀i,(pins r.toFinset (ext i)).length≤2)
    (alternative : BlockOK (physicalBag h c m x w) ext r w) :
    CanPay (cyclesOf c) (physicalBag h c m x w) w ext r.toFinset := by
  let cs := cyclesOf c; let H := physicalBag h c m x w
  have distinct (i : Fin 5) : (endpoints (ext i)).Nodup := List.Nodup.of_map _ (fresh i)
  rcases alternative with old|⟨label,extra,i₀,span,nd,three,copies,requests⟩|tri
  · exact OrdinaryExteriorCityAlgorithm.block_canPay h c m x w nn r hr B hu ext bill distinct slots old
  · exact OrdinaryExteriorThroughSquare.canPay cs H w ext _ label span extra nd three copies i₀ requests
  · obtain ⟨u,v,z,rfl⟩ := List.length_eq_three.mp tri
    exact OrdinaryExteriorAllTriangles.physical h c m x w nn u v z hr B sep cover hu ext bill fresh slots

theorem succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (capacity : Capacity (family (cyclesOf c)) (physicalBag h c m x w))
    (cycles : let B:=family (cyclesOf c); let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,BlockOK H (colors B H) r w) : (run? h c m x w).isSome=true := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w; let es:=connecting B H; let ext:=colors B H
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have listed := OrdinaryExteriorCityAlgorithm.listed_blocks c
  obtain ⟨bill,ordered,fresh⟩ := OrdinaryExteriorGroupPalette.correct_parallel (groupAt 4 B H) (idOf B) (idOf B) es
    (coherent 4 B H sep) (OrdinaryExteriorCityAlgorithm.crossing_ids B sep listed H) capacity
  change ((List.finRange 5).flatMap ext).Perm es at bill
  have distinct (i : Fin 5) : (endpoints (ext i)).Nodup := List.Nodup.of_map _ (fresh i)
  have rows : ∀U∈B,CanPay cs H w ext U := by
    intro U hu
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    subst U
    have slots := OrdinaryExteriorCityAlgorithm.palette_slots B sep listed H ext bill ordered _ hu
    exact block_canPay h c m x w nn r hr B sep (OrdinaryChordCreditGuarantee.partition c).2 hu ext bill fresh slots (cycles r hr)
  exact OrdinaryExteriorThroughAlgorithm.with_palette_sufficient h c m x w ext sym nn (fun _ => ⟨bill,ordered⟩) distinct rows

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val :=
  OrdinaryExteriorThroughAlgorithm.with_palette_correct h c m x w _ even sym co mo xo t hit

theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (capacity : Capacity (family (cyclesOf c)) (physicalBag h c m x w))
    (cycles : let B:=family (cyclesOf c); let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,BlockOK H (colors B H) r w) :
    ∃t : Tour (List.range n),run? h c m x w=some t ∧
      4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val := by
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp (succeeds h c m x w sym nn capacity cycles)
  exact ⟨t,found,correct h c m x w even sym co mo xo t found⟩

end OrdinaryExteriorGroupAlgorithm
#print axioms OrdinaryExteriorGroupAlgorithm.succeeds
#print axioms OrdinaryExteriorGroupAlgorithm.correct
#print axioms OrdinaryExteriorGroupAlgorithm.four_fifths
