import OrdinarySourceForestDensity
import OrdinarySourceCutCover
import OrdinarySourceSmallClosed

/-! A four-city set whose cover boundary has size two contains an entire
cover cycle as soon as it partially meets a marked triangle or square.
That full cycle uses at least three cities, so exactly one of the four
can belong to the partially met marked row. -/
namespace OrdinarySourceFourSplit
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
open OrdinaryColors OrdinarySourceCutCover OrdinarySourceForestDensity Finset
open scoped BigOperators
variable {n : Nat}

private theorem cut_sum (c : First n 2) (U : Finset (Fin n)) :
    (∑ i : Fin (cyclesOf c).length, crossing (labels U) (circuit (((cyclesOf c).get i).map Fin.val))) =
    boundary (labels U) (edgeList (chosen c)) := by
  change (∑ i : Fin (cyclesOf c).length, crossing (U.image Fin.val) (circuit (((cyclesOf c).get i).map Fin.val))) = _
  rw [←sum_rows U (cyclesOf c)]
  have equal := ((cyclesOf_edges c).filter (fun e => xor (decide (e.1∈labels U)) (decide (e.2∈labels U)))).length_eq
  apply equal.trans
  apply congrArg List.length
  apply List.filter_congr; intro e _
  by_cases a : e.1∈labels U <;> by_cases b : e.2∈labels U <;> simp [a,b]

/-- More generally the full-cycle argument works for every original
cover row of at most four cities, whether it is marked or not. -/
theorem original_row (c : First n 2) (U : Finset (Fin n)) (four : U.card=4)
    (two : boundary (labels U) (edgeList (chosen c))=2) (i : Fin (cyclesOf c).length)
    (small : ((cyclesOf c).get i).toFinset.card≤4)
    (hit : (((cyclesOf c).get i).toFinset ∩ U).Nonempty)
    (miss : (((cyclesOf c).get i).toFinset \ U).Nonempty) :
    (((cyclesOf c).get i).toFinset ∩ U).card=1 := by
  classical
  let cs := cyclesOf c
  let B (i : Fin cs.length) := (cs.get i).toFinset
  let cost (i : Fin cs.length) := crossing (labels U) (circuit ((cs.get i).map Fin.val))
  have mixed (j : Fin cs.length) (inside : (B j ∩ U).Nonempty) (outside : (B j \ U).Nonempty) : 2≤cost j := by
    obtain ⟨v,hv⟩ := inside; obtain ⟨z,hz⟩ := outside
    have vin := mem_inter.mp hv
    have zout := mem_sdiff.mp hz
    refine partial_cycle _ _ ⟨v.val,List.mem_map_of_mem _ (List.mem_toFinset.mp vin.1),mem_image_of_mem _ vin.2⟩
      ⟨z.val,List.mem_map_of_mem _ (List.mem_toFinset.mp zout.1),?_⟩
    intro yes; obtain ⟨a,ma,eq⟩ := mem_image.mp yes; exact zout.2 ((Fin.ext eq : a=z) ▸ ma)
  have leaves : ∃ z∈U, z∉B i := by
    by_contra! h
    obtain ⟨v,vm⟩ := miss
    have vm := mem_sdiff.mp vm
    have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      (show U⊆B i ∧ U≠B i from ⟨h,fun eq => vm.2 (eq.symm ▸ vm.1)⟩))
    change (B i).card≤4 at small
    omega
  obtain ⟨z,uz,other⟩ := leaves
  obtain ⟨j,jz⟩ := OrdinarySourceSmallClosed.covers c z
  have within : z∈B j := List.mem_toFinset.mpr jz
  have ne : i≠j := fun e => other (e.symm ▸ within)
  have contains : B j ⊆ U := by
    intro v hv
    by_contra outside
    have bound := mixed i hit miss
    have twice := mixed j ⟨z,mem_inter.mpr ⟨within,uz⟩⟩ ⟨v,mem_sdiff.mpr ⟨hv,outside⟩⟩
    have lower : cost i+cost j ≤ ∑ t, cost t := by
      calc
        _ = ∑ t ∈ ({i,j} : Finset (Fin cs.length)), cost t := by rw [sum_pair ne]
        _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have total : (∑ t, cost t)=2 := (cut_sum c U).trans two
    omega
  have nd := List.nodup_flatten.mp (cyclesOf_unique c)
  have disjoint : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro v a b
    have blocks := List.pairwise_iff_get.mp nd.2
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact blocks i j lt (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)
    · exact blocks j i lt (List.mem_toFinset.mp b) (List.mem_toFinset.mp a)
  have girth : 3≤(B j).card := by
    rw [show (B j).card=(cs.get j).length from List.toFinset_card_of_nodup (nd.1 _ (List.get_mem ..))]
    have hs : (cs.get j).map Fin.val ∈ (cyclesOf c).map (List.map Fin.val) :=
      List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
    rw [cyclesOf_labels] at hs
    simpa only [List.length_map] using (projected_cover c).2.2 _ hs
  have sub : (B i ∩ U) ⊆ U := inter_subset_right
  have dis : Disjoint (B i ∩ U) (B j) := disjoint.mono_left inter_subset_left
  have cap := card_le_card (union_subset sub contains)
  rw [card_union_of_disjoint dis] at cap
  change (B i ∩ U).card=1
  have positive : 0<(B i∩U).card := card_pos.mpr hit
  omega

theorem four_split (large : 5≤n) (c : First n 2) (m : First n 1) (U : Finset (Fin n)) (four : U.card=4)
    (two : boundary (labels U) (edgeList (chosen c))=2) (i : K (relaxed large c m))
    (hit : ((((relaxed large c m).cycles.get i.val).toFinset) ∩ U).Nonempty)
    (miss : ((((relaxed large c m).cycles.get i.val).toFinset) \ U).Nonempty) :
    ((((relaxed large c m).cycles.get i.val).toFinset) ∩ U).card=1 := by
  let es := edgeList (chosen m)
  let d := relaxed large c m
  let j : Fin (cyclesOf c).length := ⟨i.val.val,by
    have hi := i.val.isLt
    change i.val.val < ((cyclesOf c).map (align es)).length at hi
    rwa [List.length_map] at hi⟩
  have transformed : d.cycles.get i.val=align es ((cyclesOf c).get j) := by
    change (((cyclesOf c).map (align es)).get i.val) = _
    simp only [List.get_eq_getElem,List.getElem_map]
  have same : (d.cycles.get i.val).toFinset=((cyclesOf c).get j).toFinset :=
    (congrArg List.toFinset transformed).trans (OrdinarySourceSmallClosed.align_set es ((cyclesOf c).get j))
  have small : ((cyclesOf c).get j).toFinset.card≤4 := by
    rw [←same]
    have cap := List.toFinset_card_le (d.cycles.get i.val)
    have lengths : (d.cycles.get i.val).length=3 ∨ (d.cycles.get i.val).length=4 := i.property.2
    omega
  exact same.symm ▸ original_row c U four two j small (same ▸ hit) (same ▸ miss)

end OrdinarySourceFourSplit
#print axioms OrdinarySourceFourSplit.four_split
