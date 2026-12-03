import OrdinarySourceTightPacking
import OrdinarySourceTightQuotient

/-! Detect all tight sets by testing only the original matched pairs and
marked cycle rows. Add every singleton before selecting maximal blocks. -/
namespace OrdinarySourceTightCandidates
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceCutBalance OrdinarySourceTightPacking OrdinaryColors OrdinaryCutDensity TourAlgorithm Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

def pairSet (n : Nat) (e : Edge) : Finset (Fin n) :=
  univ.filter (fun v => v.val=e.1 ∨ v.val=e.2)

def candidates (d : Data n) (M : List Edge) :=
  M.toFinset.image (pairSet n) ∪ (univ : Finset (K d)).image (body d)

def active (H : List Edge) (d : Data n) (M : List Edge) :=
  ((candidates d M).filter (fun U => 2≤U.card ∧ inner (labels U) H=5*(U.card-1))) ∪
    (univ : Finset (Fin n)).image (fun v => {v})

def atoms (H : List Edge) (d : Data n) (M : List Edge) :=
  let blocks := active H d M
  blocks.filter (fun U => (blocks.filter (fun V => U ⊂ V))=∅)

private theorem marked_count (d : Data n) : 3*Fintype.card (K d)≤n := by
  have girth (i : K d) : 3≤(body d i).card := by
    change 3≤(d.cycles.get i.val).toFinset.card
    rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp d.unique).1 _ (List.get_mem ..))]
    have sides : (d.cycles.get i.val).length=3 ∨ (d.cycles.get i.val).length=4 := i.property.2
    rcases sides with three|four
    · exact three.ge
    · exact four.symm ▸ (by decide : 3≤4)
  calc
    _ = ∑ _i : K d,(3:Nat) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm 3]
    _ ≤ ∑ i : K d,(body d i).card := sum_le_sum (fun i _ => girth i)
    _ = ((univ : Finset (K d)).biUnion (body d)).card := (card_biUnion (by
      intro i _ j _ ne; exact disjoint_left.mpr (fun _ a b => ne (own_unique d a b)))).symm
    _ ≤ n := by simpa only [Fintype.card_fin] using card_le_univ ((univ : Finset (K d)).biUnion (body d))

theorem candidate_count (h : 5≤n) (c : First n 2) (m : First n 1) :
    6*(candidates (relaxed h c m) (edgeList (chosen m))).card ≤ 5*n := by
  let d := relaxed h c m
  let M := edgeList (chosen m)
  have Ksize := marked_count d
  have Msize := (projected_matching m).length_eq
  rw [endpoints_length,List.length_range] at Msize
  change 2*M.length=n at Msize
  have unionBound := card_union_le (M.toFinset.image (pairSet n)) ((univ : Finset (K d)).image (body d))
  have left := (card_image_le (s:=M.toFinset) (f:=pairSet n)).trans (List.toFinset_card_le M)
  have right := card_image_le (s:=(univ : Finset (K d))) (f:=body d)
  rw [card_univ] at right
  change 6*(M.toFinset.image (pairSet n) ∪ (univ : Finset (K d)).image (body d)).card ≤ 5*n
  omega

private theorem names_iff (U : Finset (Fin n)) (v : Fin n) : v.val∈labels U ↔ v∈U := by
  constructor
  · intro h; obtain ⟨y,hy,eq⟩ := mem_image.mp h; exact (Fin.ext eq : y=v) ▸ hy
  · exact mem_image_of_mem _

theorem mem_candidates (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n))
    (tight : Tight (physicalBag h c m x w) U) : U∈candidates (relaxed h c m) (edgeList (chosen m)) := by
  cases OrdinarySourceTightSets.shape h c m x w U tight with
  | pair e _ hm names =>
    apply mem_union_left _; apply mem_image.mpr
    refine ⟨e,List.mem_toFinset.mpr hm,?_⟩
    ext v; rw [←names_iff U v,names]
    simp [pairSet]
  | kite i row _ => exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,row.symm⟩)

theorem mem_active (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n)) :
    U∈active (physicalBag h c m x w) (relaxed h c m) (edgeList (chosen m)) ↔ U.card=1 ∨ Tight (physicalBag h c m x w) U := by
  constructor
  · intro hu
    rcases mem_union.mp hu with ok|one
    · exact Or.inr (mem_filter.mp ok).2
    · obtain ⟨v,_,rfl⟩ := mem_image.mp one; simp
  · rintro (one|yes)
    · obtain ⟨v,rfl⟩ := card_eq_one.mp one; exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_candidates h c m x w U yes,yes⟩)

/-- The computed partition consists of the maximal tight sets and each
uncovered singleton. Both tests scan the explicit finite candidate list. -/
theorem mem_atoms (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n)) :
    U∈atoms (physicalBag h c m x w) (relaxed h c m) (edgeList (chosen m)) ↔
      (U.card=1 ∨ Tight (physicalBag h c m x w) U) ∧ ∀ V, U ⊂ V → ¬ Tight (physicalBag h c m x w) V := by
  let H := physicalBag h c m x w
  let blocks := active H (relaxed h c m) (edgeList (chosen m))
  have mem (V) : V∈blocks ↔ V.card=1 ∨ Tight H V := mem_active h c m x w V
  change U∈blocks.filter _ ↔ _
  rw [mem_filter,mem]
  constructor
  · rintro ⟨hu,empty⟩
    refine ⟨hu,fun V sub tv => ?_⟩
    have yes := mem_filter.mpr ⟨(mem V).mpr (Or.inr tv),sub⟩
    exact not_mem_empty V (empty ▸ yes)
  · rintro ⟨hu,maximal⟩
    refine ⟨hu,eq_empty_iff_forall_not_mem.mpr ?_⟩
    intro V hv
    obtain ⟨hv,sub⟩ := mem_filter.mp hv
    have size := card_lt_card sub
    rcases (mem V).mp hv with one|tv
    · rcases hu with oneU|tight
      · omega
      · have := tight.1; omega
    · exact maximal V sub tv

theorem computes_maxima (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    (atoms H (relaxed h c m) (edgeList (chosen m))).filter (fun U => 2≤U.card) = maximalBlocks n H := by
  dsimp only; ext U; rw [mem_filter,mem_atoms,mem_maximal]
  constructor
  · rintro ⟨⟨one|tight,maximal⟩,two⟩
    · omega
    · refine ⟨tight,fun V tv sub => ?_⟩
      by_contra ne; exact maximal V (ssubset_of_subset_of_ne sub ne) tv
  · rintro ⟨tight,maximal⟩
    exact ⟨⟨Or.inr tight,fun V sub tv => sub.2 (by rw [maximal V tv sub.1])⟩,tight.1⟩

/-- The polynomial-size scan yields exactly the partition used for
the strict quotient inequalities, including every uncovered city. -/
theorem computes_partition (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    atoms H (relaxed h c m) (edgeList (chosen m))=OrdinarySourceTightQuotient.allBlocks H n := by
  dsimp only; ext U; rw [mem_atoms,OrdinarySourceTightQuotient.mem_allBlocks]; rfl

end OrdinarySourceTightCandidates
#print axioms OrdinarySourceTightCandidates.candidate_count
#print axioms OrdinarySourceTightCandidates.mem_atoms
#print axioms OrdinarySourceTightCandidates.computes_maxima
#print axioms OrdinarySourceTightCandidates.computes_partition
