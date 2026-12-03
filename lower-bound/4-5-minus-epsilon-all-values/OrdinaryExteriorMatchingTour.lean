import OrdinaryExteriorBranchAlgorithm

/-! From a coloured exterior bag to an ordinary Max-TSP tour. A palette of
matchings on the cycle blocks suffices, regardless of the support graph. -/
namespace OrdinaryExteriorMatchingTour
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorThroughAlgorithm (idOf)
open OrdinaryExteriorThroughPorts (pins pins_length projected_degree)
open OrdinaryExteriorMixedGroups (square group)
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryTriangleQuotient (Peel project)
open private project_degree from OrdinaryTriangleQuotient
open private row_ok from OrdinaryExteriorBranchAlgorithm
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

/-- Removing the first edge of any ordered matching leaves its endpoints isolated. -/
theorem matching_peel (owner : Nat → Nat) (es : List Edge)
    (nd : ((endpoints es).map owner).Nodup) : Peel (es.map (project owner)) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    change (owner e.1 :: owner e.2 :: (endpoints es).map owner).Nodup at nd
    obtain ⟨unused,tail⟩ := List.nodup_cons.mp nd
    apply Peel.cons _ (ih (List.nodup_cons.mp tail).2)
    left
    exact (project_degree owner (owner e.1) es).trans (List.count_eq_zero.mpr
      (fun he => unused (List.mem_cons_of_mem _ he)))

/-- Distinct block labels imply distinct grouped city labels because grouping
preserves the block label of every city. -/
theorem grouped_fresh (B : Family n) (H : List Edge) (sep : Separate B) (es : List Edge)
    (nd : ((endpoints es).map (idOf B)).Nodup) : ((endpoints es).map (group B H)).Nodup := by
  apply List.Nodup.of_map (idOf B)
  simpa only [List.map_map,Function.comp_def,OrdinaryExteriorMixedGroups.coherent B H sep] using nd

/-- A matching of block labels creates at most one pin in each physical block. -/
theorem pins_le_one (B : Family n) (sep : Separate B) (listed : ∀U∈B,U∈blockList n B)
    (U : Finset (Fin n)) (hu : U∈B) (es : List Edge) (cross : ∀e∈es,crosses B e)
    (nd : ((endpoints es).map (idOf B)).Nodup) : (pins U es).length≤1 := by
  rw [pins_length B U hu es cross,←projected_degree B sep U hu listed es cross,project_degree]
  exact List.nodup_iff_count_le_one.mp nd _

/-- Apply the local triangle and tight-square rows to the given five exterior lists. -/
def solve (cs : List (List (Fin n))) (H : List Edge) (w : Weights) (ext : Palette) : Tour (List.range n) :=
  OrdinaryExteriorBlockPieces.solve w (family cs) (OrdinaryExteriorBranchAlgorithm.rows cs H w ext) ext

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)

/-- A complete exterior palette with peelable colours and feasible pins pays
for the whole physical source. The conclusion concerns the computed tour. -/
theorem with_palette (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting (family (cyclesOf c)) (physicalBag h c m x w)))
    (peel : ∀i,Peel ((ext i).map (project (idOf (family (cyclesOf c))))))
    (fresh : ∀i,((endpoints (ext i)).map (group (family (cyclesOf c)) (physicalBag h c m x w))).Nodup)
    (room : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      ∀U∈B,degree U es≤10 → ∀i,(pins U (ext i)).length≤2)
    (cycles : ∀r∈cyclesOf c,square (physicalBag h c m x w) r.toFinset ∨ r.length=3) :
    let cs:=cyclesOf c; let H:=physicalBag h c m x w
    edgeWeight w H≤5*cycleCost w (solve cs H w ext).val := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w
  let f:=OrdinaryExteriorBranchAlgorithm.rows cs H w ext
  obtain ⟨sep,cover⟩ := OrdinaryChordCreditGuarantee.partition c
  have localRows := row_ok h c m x w nn ext bill fresh room cycles
  have inhabited (U : Finset (Fin n)) (hu : U∈B) : U.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rcases cycles r hr with sq|tri
    · exact card_pos.mp (by rw [sq.1]; decide)
    · obtain ⟨u,v,z,rfl⟩ := List.length_eq_three.mp tri; exact ⟨u,by simp⟩
  have geom := OrdinaryExteriorBlockPieces.geometry w H B f ext sep cover inhabited bill
    (fun i => List.Nodup.of_map _ (fresh i)) peel localRows
  have account := OrdinaryExteriorBlockPieces.account w H B f ext sep cover inhabited bill localRows (source_facts h c m x w).1
  exact account.trans (OrdinaryExteriorPieces.charge w (List.range n) (idOf B) _ ext geom sym nn)

/-- For block matchings all geometric and pin hypotheses follow from the bill
and distinct block endpoints in each colour. -/
theorem matching_source (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting (family (cyclesOf c)) (physicalBag h c m x w)))
    (matching : ∀i,((endpoints (ext i)).map (idOf (family (cyclesOf c)))).Nodup)
    (cycles : ∀r∈cyclesOf c,square (physicalBag h c m x w) r.toFinset ∨ r.length=3) :
    let cs:=cyclesOf c; let H:=physicalBag h c m x w
    edgeWeight w H≤5*cycleCost w (solve cs H w ext).val := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  apply with_palette h c m x w sym nn ext bill (fun i => matching_peel _ _ (matching i))
    (fun i => grouped_fresh B H sep _ (matching i)) _ cycles
  dsimp only
  intro U hu _ i
  have cross (e : Edge) (he : e∈ext i) := of_decide_eq_true (List.mem_filter.mp (bill.mem_iff.mp
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))).2
  exact (pins_le_one B sep (OrdinaryExteriorCityAlgorithm.listed_blocks c) U hu _ cross (matching i)).trans (by decide : 1≤2)

/-- Ordinary four-fifths for any supplied, complete palette of five block matchings. -/
theorem four_fifths (even : n%2=0) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting (family (cyclesOf c)) (physicalBag h c m x w)))
    (matching : ∀i,((endpoints (ext i)).map (idOf (family (cyclesOf c)))).Nodup)
    (cycles : ∀r∈cyclesOf c,square (physicalBag h c m x w) r.toFinset ∨ r.length=3) :
    let cs:=cyclesOf c; let H:=physicalBag h c m x w
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w (solve cs H w ext).val :=
  (source_weight h c m x w even sym co mo xo).trans (matching_source h c m x w sym nn ext bill matching cycles)

end OrdinaryExteriorMatchingTour
#print axioms OrdinaryExteriorMatchingTour.with_palette
#print axioms OrdinaryExteriorMatchingTour.matching_source
#print axioms OrdinaryExteriorMatchingTour.four_fifths
