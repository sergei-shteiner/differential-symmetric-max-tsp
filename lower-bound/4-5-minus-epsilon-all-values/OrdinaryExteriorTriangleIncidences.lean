import OrdinaryExteriorTriangleSlack

/-! Exact single-city incidence accounting for an exterior palette on a partition.
A colour that forces a triangle side cannot simultaneously pin its opposite city. -/
namespace OrdinaryExteriorTriangleIncidences
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorTriangleQuota (City Color)
open OrdinaryExteriorTriangleQuotaPrice (labelsReq side city)
open private actual_sides from OrdinaryExteriorTriangleFourCopies
open private bag from OrdinaryExteriorTriangleQuotaPrice
open private labels_unique from OrdinaryTightRainbowExternal
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
variable {n : Nat}

private theorem split_count (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃V∈B,v∈V)
    (H : List Edge) (valid : ∀e∈H,e.1<n ∧ e.2<n)
    (U : Finset (Fin n)) (hu : U∈B) (q : Nat) (inU : q∈labels U) :
    (endpoints (connecting B H)).count q+(endpoints (innerBag H U)).count q=(endpoints H).count q := by
  have town (a : Nat) (ha : a<n) : a∈labels (joined B) := by
    obtain ⟨V,hV,inV⟩ := cover ⟨a,ha⟩
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_biUnion.mpr ⟨V,hV,inV⟩,rfl⟩
  have cut (e : Edge) (ok : e.1<n ∧ e.2<n) (touch : q=e.1 ∨ q=e.2) :
      crosses B e ↔ ¬OrdinarySourceTightQuotient.inside U e := by
    constructor
    · exact fun cross h => cross.2 ⟨U,hu,h⟩
    · intro h
      refine ⟨⟨town _ ok.1,town _ ok.2⟩,?_⟩
      rintro ⟨V,hV,both⟩
      have loc : q∈labels V := touch.elim (fun a => a ▸ both.1) (fun a => a ▸ both.2)
      exact h ((labels_unique B sep hu hV inU loc).symm ▸ both)
  have plus (e : Edge) (es : List Edge) :
      (endpoints (e::es)).count q=[e.1,e.2].count q+(endpoints es).count q :=
    List.count_append q [e.1,e.2] (endpoints es)
  induction H with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (fun f hf => valid f (.tail _ hf))
    let outer := crosses B e
    let inner := OrdinarySourceTightQuotient.inside U e
    have co : connecting B (e::es) = if outer then e::connecting B es else connecting B es := by
      simp only [outer,connecting,List.filter_cons,decide_eq_true_eq]
    have ci : innerBag (e::es) U = if inner then e::innerBag es U else innerBag es U := by
      simp only [inner,innerBag,List.filter_cons,OrdinarySourceTightQuotient.inside,
        OrdinarySourceTightPacking.inside,decide_eq_true_eq]
    rw [co,ci,plus]
    by_cases touch : q=e.1 ∨ q=e.2
    · have eq := cut e (valid e (.head _)) touch
      change outer ↔ ¬inner at eq
      by_cases inside : inner
      · rw [if_neg (fun a => eq.mp a inside),if_pos inside,plus]; omega
      · rw [if_pos (eq.mpr inside),if_neg inside,plus]; omega
    · have miss : [e.1,e.2].count q=0 := List.count_eq_zero.mpr (by simpa using touch)
      by_cases ho : outer <;> by_cases hi : inner <;> simp only [ho,hi,if_true,if_false,plus,miss,zero_add] <;> exact tail

/-- Each physical incidence of a city in this block is accounted for once,
either by its internal edge or by a unique pin in its colour. -/
theorem exact_count (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃V∈B,v∈V)
    (H : List Edge) (valid : ∀e∈H,e.1<n ∧ e.2<n)
    (U : Finset (Fin n)) (hu : U∈B) (q : Nat) (inU : q∈labels U)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (fresh : ∀i,(endpoints (ext i)).Nodup) :
    (univ.filter (fun i => q∈pins U (ext i))).card+(endpoints (innerBag H U)).count q=(endpoints H).count q := by
  have row (i : Fin 5) : (endpoints (ext i)).count q=if q∈pins U (ext i) then 1 else 0 := by
    have mem : q∈pins U (ext i) ↔ q∈endpoints (ext i) := by simp [pins,inU]
    by_cases hm : q∈endpoints (ext i)
    · rw [if_pos (mem.mpr hm)]; exact List.count_eq_one_of_mem (fresh i) hm
    · rw [if_neg (fun h => hm (mem.mp h))]; exact List.count_eq_zero.mpr hm
  have allRows (is : List (Fin 5)) : (endpoints (is.flatMap ext)).count q =
      (is.map (fun i => if q∈pins U (ext i) then 1 else 0)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,show endpoints (ext i++is.flatMap ext)=endpoints (ext i)++endpoints (is.flatMap ext)
        from List.flatMap_append _ _ _,List.count_append,row,ih,List.map_cons,List.sum_cons]
  have perm := (bill.flatMap_right (fun e : Edge => [e.1,e.2])).count_eq q
  change (endpoints ((List.finRange 5).flatMap ext)).count q=(endpoints (connecting B H)).count q at perm
  rw [allRows,←List.ofFn_eq_map,List.sum_ofFn,←Finset.card_filter] at perm
  rw [perm]
  exact split_count B sep cover H valid U hu q inU

/-- A side's forced-colour quota is automatic whenever the total physical
degree of its opposite city reaches the triangle's internal edge count. -/
theorem opposite (u v z : Fin n) (nd : [u.val,v.val,z.val].Nodup)
    (H : List Edge) (valid : ∀e∈H,e.1<e.2 ∧ e.2<n)
    (B : Family n) (sep : Separate B) (cover : ∀v : Fin n,∃V∈B,v∈V) (hu : [u,v,z].toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H))
    (fresh : ∀i,(endpoints (ext i)).Nodup) (j : City)
    (big : (innerBag H [u,v,z].toFinset).length≤(endpoints H).count (city u v z j)) :
    (univ.filter (fun i => labelsReq u v z (fun k => pins [u,v,z].toFinset (ext k)) i=univ.erase j)).card ≤
    5-(innerBag H [u,v,z].toFinset).count (side u v z j) := by
  let U := [u,v,z].toFinset
  let I := innerBag H U
  let q := city u v z j
  let req := labelsReq u v z (fun k => pins U (ext k))
  let F := univ.filter (fun i => req i=univ.erase j)
  let P := univ.filter (fun i => q∈pins U (ext i))
  have inU : q∈labels U := by
    fin_cases j <;> simp [q,OrdinaryExteriorTriangleQuotaPrice.city,labels,U]
  have count := exact_count B sep cover H (fun e he => ⟨lt_trans (valid e he).1 (valid e he).2,(valid e he).2⟩)
    U hu q inU ext bill fresh
  change P.card+(endpoints I).count q=(endpoints H).count q at count
  have degree := (bag u v z nd (fun _ _ => 0) I (actual_sides u v z H (fun e he => (valid e he).1))).2.2 j
  change (endpoints I).count q+I.count (side u v z j)=I.length at degree
  have apart : Disjoint F P := disjoint_left.mpr (by
    intro i hf hp
    have has : j∈req i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩
    rw [(mem_filter.mp hf).2] at has
    exact (mem_erase.mp has).1 rfl)
  have total : F.card+P.card≤5 := by
    rw [←card_union_of_disjoint apart]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 5)
  change I.length≤(endpoints H).count q at big
  change F.card≤5-I.count (side u v z j)
  omega

end OrdinaryExteriorTriangleIncidences
#print axioms OrdinaryExteriorTriangleIncidences.opposite
