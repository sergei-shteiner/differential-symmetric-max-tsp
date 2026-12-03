import OrdinaryExteriorThroughAlgorithm

/-! Translate degrees on block labels back into lists of actual requested
cities. Every crossing copy contributes exactly one city to each end block. -/
namespace OrdinaryExteriorThroughPorts
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryExteriorThroughAlgorithm (idOf colors)
open OrdinaryTriangleQuotient (project)
open private dcons from OrdinaryTightRainbowExternal
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

def pins (U : Finset (Fin n)) (xs : List Edge) := (endpoints xs).filter (fun v => decide (v∈labels U))

theorem pin_mem (U : Finset (Fin n)) (xs : List Edge) (v : Nat) :
    v∈pins U xs ↔ v∈labels U ∧ ∃e∈xs,v=e.1 ∨ v=e.2 := by
  simp [pins,endpoints,List.mem_flatMap,and_comm]

theorem pins_length (B : Family n) (U : Finset (Fin n)) (hu : U∈B) (xs : List Edge)
    (cross : ∀e∈xs,crosses B e) : (pins U xs).length=degree U xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have off := (cross e (.head _)).2
    have ne : ¬(e.1∈labels U ∧ e.2∈labels U) := fun both => off ⟨U,hu,both⟩
    have tail := ih (fun q hq => cross q (.tail _ hq))
    change (([e.1,e.2] ++ endpoints es).filter _).length=_
    rw [List.filter_append,List.length_append,dcons]
    change _+(pins U es).length=_
    by_cases a : e.1∈labels U <;> by_cases b : e.2∈labels U <;> simp_all [touch]

theorem projected_degree (B : Family n) (sep : Separate B) (U : Finset (Fin n)) (hu : U∈B)
    (listed : ∀A∈B,A∈blockList n B) (xs : List Edge) (cross : ∀e∈xs,crosses B e) :
    OrdinaryTriangleQuotient.degree ((blockList n B).indexOf U) (xs.map (project (idOf B)))=degree U xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ha,hb,apart,va,vb⟩ := owner_cross B sep e (cross e (.head _))
    let pt := (blockList n B).indexOf U
    have eq (v : Nat) (hv : owner B v∈B) (atOwner : v∈labels (owner B v)) : idOf B v=pt ↔ v∈labels U := by
      constructor
      · intro same
        have own := (List.indexOf_inj (listed _ hv) (listed U hu)).mp same
        exact own ▸ atOwner
      · intro inside
        exact congrArg (fun A => (blockList n B).indexOf A) (owner_of B sep U hu inside)
    have a := eq e.1 ha va; have b := eq e.2 hb vb
    have ne : ¬(e.1∈labels U ∧ e.2∈labels U) := fun both => (cross e (.head _)).2 ⟨U,hu,both⟩
    have tail := ih (fun q hq => cross q (.tail _ hq))
    rw [List.map_cons,OrdinaryTriangleQuotient.degree,dcons,tail]
    change ((if idOf B e.1=pt then 1 else 0)+(if idOf B e.2=pt then 1 else 0))+_=_
    rw [if_congr a rfl rfl,if_congr b rfl rfl]
    by_cases l : e.1∈labels U <;> by_cases r : e.2∈labels U <;> simp_all [touch]

/-- Every block has at most two physical ports of any one computed colour. -/
theorem counted (B : Family n) (sep : Separate B) (listed : ∀U∈B,U∈blockList n B) (H : List Edge)
    (cap : ∀v,OrdinaryTriangleQuotient.degree v ((connecting B H).map (project (idOf B)))≤5) :
    ((List.finRange 5).flatMap (colors B H)).Perm (connecting B H) ∧
    ∀U∈B,∀i,(pins U (colors B H i)).length≤2 := by
  let es := connecting B H
  have cross (e : Edge) (he : e∈es) := of_decide_eq_true (List.mem_filter.mp he).2
  have apart (e : Edge) (he : e∈es) : idOf B e.1≠idOf B e.2 := by
    obtain ⟨ha,hb,ne,_⟩ := owner_cross B sep e (cross e he)
    exact fun eq => ne ((List.indexOf_inj (listed _ ha) (listed _ hb)).mp eq)
  obtain ⟨stock,order⟩ := OrdinaryExteriorLinearPalette.correct (project (idOf B)) es apart cap
  change ((List.finRange 5).flatMap (colors B H)).Perm es at stock
  refine ⟨stock,?_⟩
  intro U hu i
  have sub (e) (he : e∈colors B H i) := cross e (stock.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))
  rw [pins_length B U hu _ sub,←projected_degree B sep U hu listed _ sub]
  exact (order i).forest.two _

end OrdinaryExteriorThroughPorts
#print axioms OrdinaryExteriorThroughPorts.counted
