import OrdinaryExteriorTrianglePivot
import OrdinaryExteriorUnmarkedDegree
import OrdinaryExteriorTriangleIncidences

/-! Every selected triangle pays under a group-respecting exterior
coloring. A light triangle has degree eight at each city. This gives
the missing Hall cuts on the opposite side of the triangle. -/
namespace OrdinaryExteriorAllTriangles
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorTriangleQuotaPrice (city side labelsReq)
open OrdinaryExteriorTriangleQuota (City)
open OrdinaryExteriorTriangleGroups (groupAt)
open OrdinaryUncoveredRimSource (innerBag)
open private actual_sides from OrdinaryExteriorTriangleFourCopies
open private bag from OrdinaryExteriorTriangleQuotaPrice
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq
variable {n : Nat}

private theorem saturated (a : City → Nat) (light : ∀j,a j<4)
    (many : 8<a 0+a 1+a 2) (j : City) : a j=3 := by
  have t := light 0
  have v := light 1
  have z := light 2
  have a₀ : a 0=3 := by omega
  have a₁ : a 1=3 := by omega
  have a₂ : a 2=3 := by omega
  have choices : j=0 ∨ j=1 ∨ j=2 :=
    (show ∀k : City,k=0 ∨ k=1 ∨ k=2 from by decide) j
  rcases choices with h|h|h <;> subst j <;> assumption

/-- All internal prices may be chosen independently. The exterior palette
must account for the original physical copies and use distinct groups
in each color. No local size, price or multiplicity test remains. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (nn : ∀u v,0≤w u v) (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c)
    (B : Family n) (sep : Separate B) (cover : ∀y : Fin n,∃U∈B,y∈U) (hu : [u,v,z].toFinset∈B) (ext : Palette)
    (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (fresh : ∀i,((endpoints (ext i)).map (groupAt 4 B (physicalBag h c m x w))).Nodup)
    (room : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let U := [u,v,z].toFinset; let H := physicalBag h c m x w; let I:=innerBag H U
  let a := fun f : City => I.count (side u v z f)
  by_cases heavy : ∃f : City,4≤a f
  · obtain ⟨f,many⟩ := heavy
    exact OrdinaryExteriorTrianglePivot.heavy h c m x w nn u v z hr B sep hu ext bill fresh room f many
  have light (f : City) : a f<4 := Nat.lt_of_not_ge (fun ge => heavy ⟨f,ge⟩)
  have degree := OrdinaryExteriorUnmarkedDegree.physical h c m x w u v z hr light
  have nd := ((List.nodup_flatten.mp (cyclesOf_unique c)).1 [u,v,z] hr).map Fin.val_injective
  have valid := (source_facts h c m x w).1
  have strict (e) (he : e∈H) := (valid e he).1
  apply OrdinaryExteriorTriangleSlack.physical h c m x w nn u v z hr B hu ext bill room
  intro j
  by_cases small : I.length≤8
  · apply OrdinaryExteriorTriangleIncidences.opposite u v z nd H valid B sep cover hu ext bill (fun i => List.Nodup.of_map _ (fresh i)) j
    rw [degree]; exact small
  · obtain ⟨mass,_,_⟩ := bag u v z nd w I (actual_sides u v z H strict)
    change (∑k,a k)=I.length at mass
    rw [Fin.sum_univ_three] at mass
    have three := saturated a light (mass.symm ▸ Nat.lt_of_not_ge small)
    obtain ⟨f,k,jf,kj,kf⟩ := (show ∀j : City,∃f k : City,j≠f ∧ k≠j ∧ k≠f from by decide) j
    have charge := OrdinaryExteriorTriangleSlack.shared_city u v z nd H strict B hu ext bill j f k jf kj kf
    change _+a j+a f≤(endpoints H).count (OrdinaryExteriorTriangleQuotaPrice.city u v z k) at charge
    rw [degree k,three j,three f] at charge
    change _≤5-a j
    rw [three j]
    omega

end OrdinaryExteriorAllTriangles
#print axioms OrdinaryExteriorAllTriangles.physical
