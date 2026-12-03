import OrdinaryExteriorGroupRequests

/-! A single marked side controls all three Hall capacities of a triangle.
The two lighter sides each share a physical city with the marked side. -/
namespace OrdinaryExteriorTrianglePivot
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorTriangleQuotaPrice (city side labelsReq)
open OrdinaryExteriorTriangleQuota (City)
open OrdinaryExteriorTriangleGroups (groupAt)
open OrdinaryExteriorGroupRequests (asking left right)
open OrdinaryUncoveredRimSource (innerBag)
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

/-- All selected triangles with a side of multiplicity at least four
admit five compatible paths covering their weight under the grouped palette.
Neither tightness nor a bound on the number of crossing copies is needed. -/
theorem heavy (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (nn : ∀u v,0≤w u v) (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (B : Family n) (sep : Separate B) (hu : [u,v,z].toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (fresh : ∀i,((endpoints (ext i)).map (groupAt 4 B (physicalBag h c m x w))).Nodup)
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) (f : City)
    (many : 4≤(innerBag (physicalBag h c m x w) [u,v,z].toFinset).count (side u v z f)) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let U := [u,v,z].toFinset; let H := physicalBag h c m x w
  have simple := (List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr
  have nd : [u.val,v.val,z.val].Nodup := simple.map Fin.val_injective
  have sz : U.card=3 := List.toFinset_card_of_nodup simple
  apply OrdinaryExteriorTriangleSlack.pivot h c m x w nn u v z hr B hu ext bill room f
  · dsimp only
    intro j _
    obtain ⟨y,hy⟩ : ∃y : Fin n,y.val=city u v z j := by
      fin_cases j <;> first | exact ⟨u,rfl⟩ | exact ⟨v,rfl⟩ | exact ⟨z,rfl⟩
    rw [←hy]
    exact ((source_facts h c m x w).2.2 y).trans (by omega)
  · change (asking u v z U ext f).card≤_
    have joined := OrdinaryExteriorTriangleGroups.edge_group_at 4 (by decide) h c m x w B sep U hu sz
      (left u v z f) (right u v z f) many
    rw [OrdinaryExteriorGroupRequests.pair_zero _ _ _ nd U ext _ fresh f joined]
    exact Nat.zero_le _

end OrdinaryExteriorTrianglePivot
#print axioms OrdinaryExteriorTrianglePivot.heavy
