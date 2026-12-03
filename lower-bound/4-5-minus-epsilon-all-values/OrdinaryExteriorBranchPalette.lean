import OrdinaryExteriorTreeAlgorithm

/-! Synchronize the five colours even when an individual block has more
than ten crossing occurrences. At a small block each colour still has
at most two ends. A colour may branch at other blocks. -/
namespace OrdinaryExteriorBranchPalette
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKitePhysical OrdinaryTightRainbowExternal
  OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimAlgorithm (family)
open OrdinaryExteriorThroughAlgorithm (idOf)
open OrdinaryTriangleQuotient (project Peel)
open OrdinaryExteriorMixedGroups (group)
open OrdinaryExteriorTreeIndex (tree)
open OrdinaryExteriorTreeAlgorithm (ownerIndex blocks ranks colors)
open OrdinaryExteriorTreeDegree (incident neighbor)
open OrdinaryExteriorThroughPorts (pins pins_length projected_degree)
open private degree_count from OrdinaryExteriorTreeDegree
open private degree_perm from OrdinaryTriangleQuotient
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq

private theorem native_degree (native : Nat → Nat) (rank : Nat → Fin b) (names : List Nat)
    (injective : ∀u∈names,∀v∈names,rank u=rank v → u=v) (covered : ∀v,native v∈names)
    (v : Nat) (hv : v∈names) (es : List Edge) :
    OrdinaryTriangleQuotient.degree (rank v).val (es.map (project (fun x => (rank (native x)).val)))=
    OrdinaryTriangleQuotient.degree v (es.map (project native)) := by
  have eq (z : Nat) : (rank (native z)).val=(rank v).val ↔ native z=v :=
    ⟨fun h => injective _ (covered _) _ hv (Fin.ext h),fun h => congrArg (fun q => (rank q).val) h⟩
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,OrdinaryTriangleQuotient.degree,OrdinaryTriangleQuotient.incidence,project,eq,ih]

/-- At most five physical crossings to each individual neighbour.
Multiplicity is counted before forgetting parallel edges. -/
def Bundles (B : Family n) (H : List Edge) :=
  let es:=connecting B H; let p:=ownerIndex B es
  ∀v q,((incident es p v).filter (fun j => neighbor es p v j==q)).length≤5

theorem physical (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (forest : let B:=family (cyclesOf c); let es:=connecting B (physicalBag h c m x w)
      OrdinaryExteriorLeafOrder.Forest (es.map (project (idOf B))) (blocks B))
    (bundles : Bundles (family (cyclesOf c)) (physicalBag h c m x w)) :
    let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H; let ext:=colors B H
    ((List.finRange 5).flatMap ext).Perm es ∧ (∀i,Peel ((ext i).map (project (idOf B)))) ∧
    (∀i,((endpoints (ext i)).map (group B H)).Nodup) ∧
    ∀U∈B,degree U es≤10 → ∀i,(pins U (ext i)).length≤2 := by
  let B:=family (cyclesOf c); let H:=physicalBag h c m x w; let es:=connecting B H
  let native:=idOf B; let rank:=ranks B es; let p:=ownerIndex B es; let g:=group B H; let T:=tree es p
  let col:=OrdinaryExteriorTreeDegree.color es p g T; let orig:=OrdinaryExteriorTreeDegree.palette es p g T
  have incl (u : Nat) : native u∈blocks B := List.mem_range.mpr (Nat.lt_succ_of_le (List.indexOf_le_length ..))
  have cov : OrdinaryExteriorTreeRanking.Covered es native (blocks B) := fun e _ => ⟨incl _,incl _⟩
  have sep := (OrdinaryChordCreditGuarantee.partition c).1
  have listed := OrdinaryExteriorCityAlgorithm.listed_blocks c
  have cross := OrdinaryExteriorCityAlgorithm.crossing_ids B sep listed H
  have simple := OrdinaryExteriorTreeRanking.loopless es native (blocks B) cov cross forest
  have ord := OrdinaryExteriorTreeRanking.ordered es native (blocks B) cov cross forest
  have coherent (u v : Nat) (eq : g u=g v) : p u=p v := congrArg rank
    ((OrdinaryExteriorMixedGroups.coherent B H sep u).symm.trans
      ((congrArg native eq).trans (OrdinaryExteriorMixedGroups.coherent B H sep v)))
  obtain ⟨bill,loop,rows⟩ := OrdinaryExteriorTreeDegree.flexible es p g T coherent
    (OrdinaryExteriorTreeIndex.cover es p simple) (OrdinaryExteriorTreeIndex.ends es p simple ord)
    (fun v q => (OrdinaryExteriorPhysicalPortCap.sites h c m x w p v q).trans (by decide : 4≤5)) bundles
  change ((List.finRange 5).flatMap orig).Perm es at bill
  have each (i : Fin 5) : (colors B H i).Perm (orig i) ∧ Peel ((colors B H i).map (project native)) := by
    apply OrdinaryExteriorTreeForests.branching native (fun v => (rank v).val) (orig i) _ (rows i).2.1
    intro e he eq
    have mem : e∈es := bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,he⟩)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact loop j (Fin.ext eq)
  refine ⟨(List.Perm.flatMap_left _ (fun i _ => (each i).1)).trans bill,fun i => (each i).2,?_,?_⟩
  · intro i
    exact (((each i).1.flatMap_right (fun e : Edge => [e.1,e.2])).map g).nodup_iff.mpr (rows i).2.2
  · intro U hu small i
    let pt:=(blockList n B).indexOf U; let v:=rank pt
    have ptIn : pt∈blocks B := List.mem_range.mpr (Nat.lt_succ_of_le (List.indexOf_le_length ..))
    have same (xs : List Edge) : OrdinaryTriangleQuotient.degree v.val (xs.map (project (fun z => (p z).val)))=
        OrdinaryTriangleQuotient.degree pt (xs.map (project native)) :=
      native_degree native rank (blocks B) (fun _ a _ b => OrdinaryExteriorLeafOrder.injective_on _ _ forest a b) incl pt ptIn xs
    have crosses (e : Edge) (he : e∈es) := of_decide_eq_true (List.mem_filter.mp he).2
    have inc := degree_count es p loop v (List.finRange es.length)
    rw [List.finRange_map_get,same,projected_degree B sep U hu listed es crosses] at inc
    have bound := (rows i).1 v (inc ▸ small)
    have cut := degree_count es p loop v (OrdinaryExteriorTreeDegree.ids es col i)
    change OrdinaryTriangleQuotient.degree v.val ((orig i).map (project (fun z => (p z).val)))=_ at cut
    have hit (e : Edge) (he : e∈orig i) := crosses e (bill.mem_iff.mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,he⟩))
    rw [pins_length B U hu _ (fun e he => hit e ((each i).1.mem_iff.mp he)),←projected_degree B sep U hu listed _
      (fun e he => hit e ((each i).1.mem_iff.mp he)),degree_perm _ ((each i).1.map _),←same,cut]
    simpa only [incident,OrdinaryExteriorTreeDegree.ids,List.filter_filter,Bool.and_comm] using bound

end OrdinaryExteriorBranchPalette
#print axioms OrdinaryExteriorBranchPalette.physical
