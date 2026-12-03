import OrdinaryExteriorThroughPorts
import OrdinaryHallCoordinatedSource

/-! A selected three-city block groups the two ports of a high-multiplicity
internal edge. The representative is the edge's smaller physical city.
Four physical copies already force membership in the original matching. -/
namespace OrdinaryExteriorTriangleGroups
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryTightRainbowExternal (owner owner_of owner_cross)
open private labels_unique from OrdinaryTightRainbowExternal
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
variable {n : Nat}

private def eligible (k : Nat) (I : List Edge) (v : Nat) (e : Edge) : Bool :=
  decide (k≤I.count e ∧ (v=e.1 ∨ v=e.2))

private def atBlock (k : Nat) (H : List Edge) (U : Finset (Fin n)) (v : Nat) :=
  if U.card=3 then
    let I := innerBag H U
    ((I.find? (eligible k I v)).map Prod.fst).getD v
  else v

/-- The city identifier itself is the default singleton group. -/
def groupAt (k : Nat) (B : Family n) (H : List Edge) (v : Nat) := atBlock k H (owner B v) v

/-- Group exactly the marked fivefold sides in physical triangles. -/
def group (B : Family n) (H : List Edge) (v : Nat) := groupAt 5 B H v

/-- A changed label is explained by an actual internal edge occurrence. -/
theorem group_cases (k : Nat) (B : Family n) (H : List Edge) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) {v : Nat} (hv : v∈labels U) :
    groupAt k B H v=v ∨ U.card=3 ∧ ∃e∈innerBag H U,k≤(innerBag H U).count e ∧
      (v=e.1 ∨ v=e.2) ∧ groupAt k B H v=e.1 := by
  rw [groupAt,owner_of B sep U hu hv]
  by_cases tri : U.card=3
  · cases h : (innerBag H U).find? (eligible k (innerBag H U) v) with
    | none => exact Or.inl (by simp [atBlock,tri,h])
    | some e =>
      have pass : k≤(innerBag H U).count e ∧ (v=e.1 ∨ v=e.2) := by simpa only [eligible,decide_eq_true_eq] using (List.find?_some (p:=eligible k (innerBag H U) v) h)
      exact Or.inr ⟨tri,e,List.mem_of_find?_eq_some h,pass.1,pass.2,by simp [atBlock,tri,h]⟩
  · exact Or.inl (by simp [atBlock,tri])

/-- Representatives always stay inside the block of the original city. -/
theorem in_block_at (k : Nat) (B : Family n) (H : List Edge) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) {v : Nat} (hv : v∈labels U) : groupAt k B H v∈labels U := by
  rcases group_cases k B H sep U hu hv with same|⟨_,e,he,_,_,eq⟩
  · simpa only [same] using hv
  · have ends : e.1∈labels U ∧ e.2∈labels U := of_decide_eq_true (List.mem_filter.mp he).2
    simpa only [eq] using ends.1

theorem in_block (B : Family n) (H : List Edge) (sep : Separate B) (U : Finset (Fin n))
    (hu : U∈B) {v : Nat} (hv : v∈labels U) : group B H v∈labels U := in_block_at 5 B H sep U hu hv

/-- No contracted pair straddles a crossing edge's two blocks. -/
theorem crossing (k : Nat) (B : Family n) (H : List Edge) (sep : Separate B) (e : Edge) (cross : crosses B e) :
    groupAt k B H e.1≠groupAt k B H e.2 := by
  obtain ⟨l,r,apart,a,b⟩ := owner_cross B sep e cross
  have p := in_block_at k B H sep _ l a
  have q := in_block_at k B H sep _ r b
  exact fun eq => apart (labels_unique B sep l r p (eq ▸ q))

/-- A physical internal edge with four or more copies belongs to the
unit factor. Its endpoints therefore admit no competing marked edge. -/
theorem in_matching (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (U : Finset (Fin n)) (e : Edge) (many : 4≤(innerBag (physicalBag h c m x w) U).count e) : e∈edgeList (chosen m) := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  have lim := (List.filter_sublist (l:=physicalBag h c m x w) (p:=OrdinarySourceTightPacking.inside U)).subperm.count_le e
  change (innerBag (physicalBag h c m x w) U).count e≤(C++C++M++M++R).count e at lim
  simp only [List.count_append] at lim
  have capC := List.nodup_iff_count_le_one.mp (unique_list (chosen c)) e
  have capR : R.count e≤1 := List.nodup_iff_count_le_one.mp (heavy_simple ..) e
  change C.count e≤1 at capC
  change e∈M
  apply List.count_pos_iff.mp
  omega

/-- Evaluation on either end of a marked physical side returns exactly
the first city of that canonical edge. -/
theorem representative (k : Nat) (hk : 4≤k) (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (B : Family n) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) (tri : U.card=3) (e : Edge)
    (many : k≤(innerBag (physicalBag h c m x w) U).count e) {v : Nat} (touch : v=e.1 ∨ v=e.2) :
    groupAt k B (physicalBag h c m x w) v=e.1 := by
  let H := physicalBag h c m x w; let I := innerBag H U
  have pos : 0<I.count e := by change k≤I.count e at many; omega
  have he := List.count_pos_iff.mp pos
  have ends : e.1∈labels U ∧ e.2∈labels U := of_decide_eq_true (List.mem_filter.mp he).2
  have hv : v∈labels U := touch.elim (fun p => p ▸ ends.1) (fun p => p ▸ ends.2)
  change atBlock k H (owner B v) v=e.1
  rw [owner_of B sep U hu hv]
  cases found : I.find? (eligible k I v) with
  | none =>
    have missing := List.find?_eq_none.mp found e he
    exact False.elim (missing (by simpa [eligible] using And.intro many touch))
  | some f =>
    have good : k≤I.count f ∧ (v=f.1 ∨ v=f.2) := by simpa only [eligible,decide_eq_true_eq] using (List.find?_some (p:=eligible k I v) found)
    have hm := in_matching h c m x w U e (hk.trans many)
    have fm := in_matching h c m x w U f (hk.trans good.1)
    have same := OrdinaryHallCoordinatedSource.matching_unique _ ((projected_matching m).nodup_iff.mpr (List.nodup_range n)) fm hm good.2 touch
    change I.find? (eligible k I v)=some f at found
    simpa [atBlock,tri,show (innerBag H U).find? (eligible k (innerBag H U) v)=some f from found] using congrArg Prod.fst same

/-- Both endpoints of every marked side receive the same group.
No tightness or choice of cyclic order is required. -/
theorem same_group_at (k : Nat) (hk : 4≤k) (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (B : Family n) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) (tri : U.card=3) (e : Edge)
    (many : k≤(innerBag (physicalBag h c m x w) U).count e) :
    groupAt k B (physicalBag h c m x w) e.1=groupAt k B (physicalBag h c m x w) e.2 :=
  (representative k hk h c m x w B sep U hu tri e many (Or.inl rfl)).trans
    (representative k hk h c m x w B sep U hu tri e many (Or.inr rfl)).symm

theorem edge_group_at (k : Nat) (hk : 4≤k) (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (B : Family n) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) (tri : U.card=3) (a b : Nat)
    (many : k≤(innerBag (physicalBag h c m x w) U).count (edge a b)) :
    groupAt k B (physicalBag h c m x w) a=groupAt k B (physicalBag h c m x w) b := by
  have ends : (a=(edge a b).1 ∨ a=(edge a b).2) ∧ (b=(edge a b).1 ∨ b=(edge a b).2) := by simp only [edge]; omega
  exact (representative k hk h c m x w B sep U hu tri _ many ends.1).trans
    (representative k hk h c m x w B sep U hu tri _ many ends.2).symm

/-- The non-singleton fibres consist precisely of the two ends of one
marked physical side. No two unrelated ports in a block are identified. -/
theorem group_eq_iff (k : Nat) (hk : 4≤k) (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Third (relaxed h c m)) (w : Weights) (B : Family n) (sep : Separate B)
    (U : Finset (Fin n)) (hu : U∈B) (v t : Nat) (hv : v∈labels U) (ht : t∈labels U) :
    let H:=physicalBag h c m x w
    groupAt k B H v=groupAt k B H t ↔ v=t ∨ U.card=3 ∧ ∃e,k≤(innerBag H U).count e ∧
      (v=e.1 ∨ v=e.2) ∧ (t=e.1 ∨ t=e.2) := by
  let H := physicalBag h c m x w
  dsimp only
  constructor
  · intro eq
    rcases group_cases k B H sep U hu hv with lv|⟨three,e,_,high,vSide,gv⟩ <;>
      rcases group_cases k B H sep U hu ht with rt|⟨threeT,f,_,many,tSide,gt⟩
    · exact Or.inl (lv.symm.trans (eq.trans rt))
    · have veq := lv.symm.trans (eq.trans gt)
      exact Or.inr ⟨threeT,f,many,Or.inl veq,tSide⟩
    · exact Or.inr ⟨three,e,high,vSide,Or.inl (rt.symm.trans (eq.symm.trans gv))⟩
    · have atFirst := gv.symm.trans (eq.trans gt)
      have same := OrdinaryHallCoordinatedSource.matching_unique _ ((projected_matching m).nodup_iff.mpr (List.nodup_range n))
        (in_matching h c m x w U e (hk.trans high)) (in_matching h c m x w U f (hk.trans many)) (Or.inl rfl) (Or.inl atFirst)
      exact Or.inr ⟨three,e,high,vSide,same ▸ tSide⟩
  · rintro (rfl|⟨three,e,many,atV,atT⟩)
    · rfl
    · exact (representative k hk h c m x w B sep U hu three e many atV).trans
        (representative k hk h c m x w B sep U hu three e many atT).symm

end OrdinaryExteriorTriangleGroups
#print axioms OrdinaryExteriorTriangleGroups.in_block_at
#print axioms OrdinaryExteriorTriangleGroups.crossing
#print axioms OrdinaryExteriorTriangleGroups.representative
#print axioms OrdinaryExteriorTriangleGroups.edge_group_at

#print axioms OrdinaryExteriorTriangleGroups.group_eq_iff
