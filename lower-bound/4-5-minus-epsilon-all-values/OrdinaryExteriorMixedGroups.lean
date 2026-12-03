import OrdinaryExteriorGroupAlgorithm

/-! Give a tight square a single exterior port identifier. Its two crossing
copies are then assigned different colors, regardless of prices and of
which two physical corners they use. Triangle groups remain available. -/
namespace OrdinaryExteriorMixedGroups
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family tightBlock)
open OrdinaryExteriorThroughPorts (pins pins_length)
open OrdinaryExteriorThroughAlgorithm (idOf tryPalette?)
open OrdinaryChordThreeCutAlgorithm (CanPay)
open OrdinaryTriangleQuotient (project)
open OrdinaryExteriorTriangleGroups (groupAt in_block_at)
variable {n : Nat}
set_option maxHeartbeats 1400000
attribute [local instance 2000] instBEqOfDecidableEq

def square (H : List Edge) (U : Finset (Fin n)) := U.card=4 ∧ tightBlock H U
instance (H : List Edge) (U : Finset (Fin n)) : Decidable (square H U) := by unfold square; infer_instance

/-- Scan the canonical city indices to choose a physical representative. -/
def firstCity (U : Finset (Fin n)) := ((List.range n).find? (fun v => decide (v∈labels U))).getD 0

private theorem first_mem (U : Finset (Fin n)) (pos : U.Nonempty) : firstCity U∈labels U := by
  obtain ⟨v,hv⟩ := pos
  have lab : v.val∈labels U := mem_image.mpr ⟨v,hv,rfl⟩
  let pred := fun u => decide (u∈labels U)
  have yes : ((List.range n).find? pred).isSome := List.find?_isSome.mpr
    ⟨v.val,List.mem_range.mpr v.isLt,decide_eq_true lab⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp yes
  change (((List.range n).find? pred).getD 0)∈labels U
  rw [hq]
  exact of_decide_eq_true (List.find?_some (p:=pred) hq)

private def representative (B : Family n) (H : List Edge) (v : Nat) :=
  let U := OrdinaryTightRainbowExternal.owner B v
  if square H U then firstCity U else v

def group (B : Family n) (H : List Edge) (v : Nat) := representative B H (groupAt 4 B H v)

private theorem triangle_fresh (B : Family n) (H : List Edge) (xs : List Nat)
    (fresh : (xs.map (group B H)).Nodup) : (xs.map (groupAt 4 B H)).Nodup := by
  apply List.Nodup.of_map (representative B H)
  simpa only [List.map_map,Function.comp_def,group] using fresh

theorem at_square (B : Family n) (H : List Edge) (sep : Separate B) (U : Finset (Fin n))
    (hu : U∈B) (tight : square H U) (v : Nat) (hv : v∈labels U) : group B H v=firstCity U := by
  simp only [group,representative,owner_of B sep U hu (in_block_at 4 B H sep U hu hv),if_pos tight]

theorem coherent (B : Family n) (H : List Edge) (sep : Separate B) (v : Nat) : idOf B (group B H v)=idOf B v := by
  let t:=groupAt 4 B H v; let U:=OrdinaryTightRainbowExternal.owner B t
  have first := OrdinaryExteriorGroupAlgorithm.coherent 4 B H sep v
  change idOf B (if square H U then firstCity U else t)=idOf B v
  by_cases sq : square H U
  · rw [if_pos sq]
    have sz := sq.1
    have inside := first_mem U (card_pos.mp (by omega))
    have present : ∃A∈B,t∈labels A := by
      by_contra absent
      have empty : B.filter (fun A => t∈labels A)=∅ := eq_empty_of_forall_not_mem
        (fun A ha => absent ⟨A,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
      simp [U,OrdinaryTightRainbowExternal.owner,empty,towns] at sz
    obtain ⟨A,ha,ht⟩ := present
    have eq : U=A := owner_of B sep A ha ht
    have hu : U∈B := eq ▸ ha
    exact (congrArg (fun S => (blockList n B).indexOf S) (owner_of B sep U hu inside)).trans first
  · simpa only [if_neg sq] using first

theorem once (B : Family n) (H : List Edge) (sep : Separate B) (U : Finset (Fin n)) (hu : U∈B)
    (tight : square H U) (xs : List Edge) (cross : ∀e∈xs,crosses B e)
    (fresh : ((endpoints xs).map (group B H)).Nodup) : degree U xs≤1 := by
  rw [←pins_length B U hu xs cross]
  have sub := (List.filter_sublist (p:=fun v => decide (v∈labels U)) (l:=endpoints xs)).map (group B H)
  have simple : ((pins U xs).map (group B H)).Nodup := sub.nodup fresh
  have one : (pins U xs).map (group B H)⊆[firstCity U] := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact List.mem_singleton.mpr (at_square B H sep U hu tight v (of_decide_eq_true (List.mem_filter.mp hv).2))
  simpa only [List.length_map] using (simple.subperm one).length_le

def colors (B : Family n) (H : List Edge) := OrdinaryExteriorGroupPalette.color (group B H) (idOf B) (connecting B H)

def Capacity (B : Family n) (H : List Edge) :=
  let es:=connecting B H; let proj:=project (group B H); let gs:=es.map proj
  ∀e∈es,OrdinaryExteriorCityPalette.load (idOf B) gs (proj e)≤11+2*OrdinaryExteriorGroupPalette.copies (proj e) gs

def raw? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) := tryPalette? cs H w (colors (family cs) H)

@[noinline] private def tagged? (cs : List (List (Fin n))) (H : List Edge) (w : Weights)
    (ts : List (Fin 5 × Edge)) := tryPalette? cs H w (links ts)

private def cached? (cs : List (List (Fin n))) (H : List Edge) (w : Weights) :=
  let B:=family cs
  tagged? cs H w (OrdinaryExteriorGroupPalette.paint (group B H) (idOf B) (connecting B H))

@[csimp] private theorem raw_eq_cached : @raw? = @cached? := rfl

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
def run? := raw? (cyclesOf c) (physicalBag h c m x w) w

/-- Consume any verified coloring of the physical crossings that respects
the groups. The underlying coloring algorithm can vary. -/
theorem sufficient_for (ext : Palette) (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (bill : let B:=family (cyclesOf c); ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (ordered : ∀i,OrdinaryTriangleQuotient.OrderedForest ((ext i).map (project (idOf (family (cyclesOf c))))))
    (fresh : ∀i,((endpoints (ext i)).map (group (family (cyclesOf c)) (physicalBag h c m x w))).Nodup)
    (cycles : let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,square H r.toFinset ∨ OrdinaryExteriorGroupAlgorithm.BlockOK H ext r w) :
    (tryPalette? (cyclesOf c) (physicalBag h c m x w) w ext).isSome=true := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w; let es:=connecting B H
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have listed := OrdinaryExteriorCityAlgorithm.listed_blocks c
  change ((List.finRange 5).flatMap ext).Perm es at bill
  have oldFresh (i : Fin 5) : ((endpoints (ext i)).map (groupAt 4 B H)).Nodup :=
    triangle_fresh B H _ (fresh i)
  have distinct (i : Fin 5) : (endpoints (ext i)).Nodup := List.Nodup.of_map _ (oldFresh i)
  apply OrdinaryExteriorThroughAlgorithm.with_palette_sufficient h c m x w ext sym nn (fun _ => ⟨bill,ordered⟩) distinct
  change ∀U∈B,CanPay cs H w ext U
  intro U hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have slots := OrdinaryExteriorCityAlgorithm.palette_slots B sep listed H ext bill ordered _ hu
  rcases cycles r hr with sq|old
  · have one (i : Fin 5) : degree r.toFinset (ext i)≤1 := by
      apply once B H sep _ hu sq _ _ (fresh i)
      intro e he
      have occurrence := bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,he⟩)
      exact of_decide_eq_true (List.mem_filter.mp occurrence).2
    exact OrdinaryExteriorCityAlgorithm.block_canPay h c m x w nn r hr B hu ext bill distinct slots
      (.inr (.inr (.inl ⟨sq.2,one⟩)))
  · exact OrdinaryExteriorGroupAlgorithm.block_canPay h c m x w nn r hr B sep (OrdinaryChordCreditGuarantee.partition c).2 hu ext bill oldFresh slots old

/-- All tight squares satisfy the local hypotheses under this coloring,
including adjacent squares and two prescribed links at different cities. -/
theorem succeeds (sym : ∀u v,w u v=w v u) (nn : ∀u v,0≤w u v)
    (capacity : Capacity (family (cyclesOf c)) (physicalBag h c m x w))
    (cycles : let B:=family (cyclesOf c); let H:=physicalBag h c m x w
      ∀r∈cyclesOf c,square H r.toFinset ∨ OrdinaryExteriorGroupAlgorithm.BlockOK H (colors B H) r w) :
    (run? h c m x w).isSome=true := by
  let cs:=cyclesOf c; let B:=family cs; let H:=physicalBag h c m x w; let es:=connecting B H; let ext:=colors B H
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have listed := OrdinaryExteriorCityAlgorithm.listed_blocks c
  obtain ⟨bill,ordered,fresh⟩ := OrdinaryExteriorGroupPalette.correct_parallel (group B H) (idOf B) (idOf B) es
    (coherent B H sep) (OrdinaryExteriorCityAlgorithm.crossing_ids B sep listed H) capacity
  change ((List.finRange 5).flatMap ext).Perm es at bill
  change ∀i,((endpoints (ext i)).map (group B H)).Nodup at fresh
  exact sufficient_for h c m x w ext sym nn bill ordered fresh cycles

theorem correct (even : n%2=0) (sym : ∀u v,w u v=w v u)
    (co : OptimalFirst w c) (mo : OptimalFirst w m) (xo : OptimalThird (relaxed h c m) w x)
    (t : Tour (List.range n)) (hit : run? h c m x w=some t) :
    4*cycleCost w (exact w (List.range n)).val≤5*cycleCost w t.val :=
  OrdinaryExteriorThroughAlgorithm.with_palette_correct h c m x w _ even sym co mo xo t hit

end OrdinaryExteriorMixedGroups
#print axioms OrdinaryExteriorMixedGroups.once
#print axioms OrdinaryExteriorMixedGroups.succeeds
#print axioms OrdinaryExteriorMixedGroups.correct
