import OrdinarySubcubicSplit
import OrdinaryBalancedCityDegree
import OrdinaryInitialPipeline

/-! The two matching splits applied to the three actual source optima. Every
color class is simple on normalized undirected city pairs. Their combined
price is at least four times the optimum tour price. -/
namespace OrdinaryFiveSimpleSource
open OrdinaryFactor OrdinaryDual OrdinaryColors OrdinaryConstruction OrdinaryCoverDecode
open OrdinaryCoverGraph OrdinaryCoverGadgets OrdinaryCoverAssembly OrdinaryCoverOutput
open OrdinaryTourLift OrdinaryRelaxedCover OrdinaryKiteCycles OrdinaryBalancedRounding
open OrdinaryInitialPipeline OrdinaryInitialOptimization PathSplice TourAlgorithm Finset
set_option maxHeartbeats 1500000
variable {n : Nat}

private def indexed {I A : Type*} (is : List I) (xs : I → List A) :=
  is.flatMap (fun i => (xs i).map (i,·))

private theorem indexed_mem {I A : Type*} {is : List I} {xs : I → List A} {i : I} {a : A} :
    (i,a) ∈ indexed is xs ↔ i∈is ∧ a∈xs i := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    cases eq; exact ⟨hj,hb⟩
  · rintro ⟨hi,ha⟩; exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

private theorem indexed_nodup {I A : Type*} (is : List I) (xs : I → List A)
    (distinct : is.Nodup) (localND : ∀ i,(xs i).Nodup) : (indexed is xs).Nodup := by
  induction is with
  | nil => simp [indexed]
  | cons i is ih =>
    obtain ⟨out,simple⟩ := List.nodup_cons.mp distinct
    apply List.Nodup.append ((localND i).map (fun _ _ h => congrArg Prod.snd h)) (ih simple)
    intro e here there
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp here
    exact out (indexed_mem.mp there).1

private theorem indexed_map {I A B : Type*} (is : List I) (xs : I → List A) (f : I → A → B) :
    (indexed is xs).map (fun e => f e.1 e.2) = is.flatMap (fun i => (xs i).map (f i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [indexed,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def] at *; rw [ih]

private def ordinarySlots (d : Data n) (X : TagSet d) := (plains d).filter (fun a => a ∈ restrict X none)
private def ws (d : Data n) (X : TagSet d) (i : K d) := whole (shape d i) (restrict X (some i))
private def hs (d : Data n) (X : TagSet d) (b : Bool) (i : K d) := roundedPart (shape d i) (restrict X (some i)) b

private def slots (d : Data n) (X : TagSet d) (b : Bool) : List (P d ⊕ (K d × Fin 6)) :=
  (ordinarySlots d X).map Sum.inl ++
    ((indexed (indices d) (ws d X) ++ indexed (indices d) (hs d X b)).map Sum.inr)

private theorem local_dis (k : Kite) (X : Finset Tag) (side : Bool) :
    List.Disjoint (whole k X) (roundedPart k X side) := by
  intro e hw hh
  have two := (List.mem_filter.mp hw).2
  have one := (List.mem_filter.mp ((List.mem_filter.mp hh).1)).2
  change (multiplicity k X e == 2)=true at two
  change (multiplicity k X e == 1)=true at one
  rw [beq_iff_eq.mp two] at one; contradiction

private theorem slots_simple (d : Data n) (X : TagSet d) (b) : (slots d X b).Nodup := by
  have ids : (indices d).Nodup := sort_nodup (·≤·) (univ : Finset (K d))
  have ps : (plains d).Nodup := sort_nodup _ _
  have all : allEdges.Nodup := by decide
  have a := indexed_nodup (indices d) (ws d X) ids (fun i => by unfold ws whole; exact all.filter _)
  have t := indexed_nodup (indices d) (hs d X b) ids (fun i => by unfold hs roundedPart part single; exact (all.filter _).filter _)
  have dis : List.Disjoint (indexed (indices d) (ws d X)) (indexed (indices d) (hs d X b)) := by
    rintro ⟨i,e⟩ hw hh; exact local_dis _ _ b (indexed_mem.mp hw).2 (indexed_mem.mp hh).2
  apply List.Nodup.append ((ps.filter _).map Sum.inl_injective) ((a.append t dis).map Sum.inr_injective)
  intro x hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,h⟩ := List.mem_map.mp hy
  contradiction

private theorem slots_live (d : Data n) (X : TagSet d) (b) (j) (hj : j∈slots d X b) :
    j ∈ liveSlots (P d) (shape d) := by
  rcases List.mem_append.mp hj with p|k
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp p; simp [liveSlots]
  · obtain ⟨⟨i,e⟩,he,rfl⟩ := List.mem_map.mp k
    simp only [liveSlots,mem_filter,mem_univ,true_and,decide_eq_true_eq]
    by_contra outside
    have z : multiplicity (shape d i) (restrict X (some i)) e=0 := by
      simp [multiplicity,weightedPorts,outside,count]
    rcases List.mem_append.mp he with wh|ha
    · have h := (List.mem_filter.mp (indexed_mem.mp wh).2).2
      change (multiplicity (shape d i) _ e == 2)=true at h; simp [z] at h
    · have h := (List.mem_filter.mp ((List.mem_filter.mp (indexed_mem.mp ha).2).1)).2
      change (multiplicity (shape d i) _ e == 1)=true at h; simp [z] at h

private theorem slot_bill (d : Data n) (X : TagSet d) (c m : List Edge) (b : Bool) :
    let o := OrdinaryBalancedCityDegree.rounded d X c m []
    (slots d X b).map (key (plain d) (shape d) (city d)) =
      o.whole ++ (if b then o.leftHalves else o.rightHalves) := by
  have expand (f : K d → List (Fin 6)) := indexed_map (indices d) f (fun i => kiteEdge (shape d i) (city d i))
  cases b <;> simp only [slots,List.map_append,List.map_map,Function.comp_def,key,
    expand,OrdinaryBalancedCityDegree.rounded,materialize,output,plainBag,kiteBag,ws,hs,ordinarySlots,
    Bool.false_eq_true,if_false,if_true,List.append_assoc]

/-- Every plain slot occurs at most once, the live kite slots are unique
under the physical city-pair map, and whole and single slots are disjoint. -/
theorem round_simple (d : Data n) (X : TagSet d) (c m : List Edge) (b : Bool) :
    let o := OrdinaryBalancedCityDegree.rounded d X c m []
    (o.whole ++ (if b then o.leftHalves else o.rightHalves)).Nodup := by
  dsimp only
  rw [←slot_bill d X c m b]
  apply (slots_simple d X b).map_on
  intro a ha f hf eq
  exact (catalogue d.large d.cycles d.mark d.unique).1 (slots_live d X b a ha) (slots_live d X b f hf) eq

private theorem endpoints_bounded (d : Data n) (X : TagSet d) (c m : List Edge) (b : Bool)
    (v : Nat) (hv : n≤v) :
    let o := OrdinaryBalancedCityDegree.rounded d X c m []
    OrdinarySubcubicSplit.row Prod.fst Prod.snd (o.whole ++ (if b then o.leftHalves else o.rightHalves)) v=[] := by
  dsimp only
  rw [←slot_bill d X c m b]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨h,ends⟩ := List.mem_filter.mp he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  have bound (a b : Fin n) : ¬((edge a.val b.val).1=v ∨ (edge a.val b.val).2=v) := by
    simp [edge]; omega
  change decide (_=v ∨ _=v)=true at ends
  rcases x with a|⟨i,e⟩ <;> exact bound _ _ (of_decide_eq_true ends)

private theorem row_le (es : List Edge) (v : Nat) :
    (OrdinarySubcubicSplit.row Prod.fst Prod.snd es v).length≤(endpoints es).count v := by
  induction es with
  | nil => simp [OrdinarySubcubicSplit.row,endpoints]
  | cons e es ih =>
    change ((e::es).filter _).length ≤ ([e.1,e.2] ++ endpoints es).count v
    rw [List.count_append]
    by_cases h : e.1=v <;> by_cases k : e.2=v <;>
      simp [List.filter_cons,OrdinarySubcubicSplit.touches,h,k,List.count_cons,beq_iff_eq,
        OrdinarySubcubicSplit.row] at * <;> omega

private theorem rounded_cap (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (c m : List Edge) (b : Bool) (v : Nat) :
    let o := OrdinaryBalancedCityDegree.rounded d X c m []
    (OrdinarySubcubicSplit.row Prod.fst Prod.snd (o.whole ++ (if b then o.leftHalves else o.rightHalves)) v).length≤3 := by
  dsimp only
  by_cases hv : v<n
  · exact (row_le _ v).trans (OrdinaryBalancedCityDegree.rounded_degree d X ok c m [] b ⟨v,hv⟩)
  · rw [endpoints_bounded d X c m b v (Nat.le_of_not_lt hv)]; decide

def heavyBag (d : Data n) (X : TagSet d) (c m : List Edge) (w : Weights) :=
  let o := OrdinaryBalancedCityDegree.rounded d X c m []
  o.whole ++ heavier w o.leftHalves o.rightHalves

theorem heavy_simple (d : Data n) (X : TagSet d) (c m : List Edge) (w : Weights) :
    (heavyBag d X c m w).Nodup := by
  unfold heavyBag OrdinaryColors.heavier; dsimp only
  split
  · exact round_simple d X c m true
  · exact round_simple d X c m false

private theorem slot_shape (d : Data n) (X : TagSet d) (b : Bool) (x) (hx : x∈slots d X b) :
    let e := key (plain d) (shape d) (city d) x
    e.1 < e.2 ∧ e.2<n := by
  have pair (a b : Fin n) (ne : a≠b) : (edge a.val b.val).1 < (edge a.val b.val).2 ∧
      (edge a.val b.val).2<n := by
    rcases lt_or_gt_of_ne ne with ab|ba
    · change a.val < b.val at ab
      simpa only [edge,min_eq_left ab.le,max_eq_right ab.le] using And.intro ab b.isLt
    · change b.val < a.val at ba
      simpa only [edge,min_eq_right ba.le,max_eq_left ba.le] using And.intro ba a.isLt
  have live := slots_live d X b x hx
  rcases x with a|⟨i,e⟩
  · exact pair _ _ (ne_of_lt a.property.1)
  · have le : e.val < (edges (shape d i)).length := by simpa [liveSlots] using live
    have distinct : ∀ (k : Kite) (e : Fin 6), e.val < (edges k).length →
        (endsOf k e).1 ≠ (endsOf k e).2 := by intro k; cases k <;> decide
    exact pair _ _ (fun eq => distinct _ _ le (label_injective d.large d.cycles d.mark d.unique i eq))

theorem heavy_shape (d : Data n) (X : TagSet d) (c m : List Edge) (w : Weights) (e : Edge)
    (he : e∈heavyBag d X c m w) : e.1<e.2 ∧ e.2<n := by
  let o := OrdinaryBalancedCityDegree.rounded d X c m []
  have each (b : Bool) (mem : e∈o.whole ++ (if b then o.leftHalves else o.rightHalves)) : e.1<e.2 ∧ e.2<n := by
    rw [←slot_bill d X c m b] at mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact slot_shape d X b x hx
  unfold heavyBag OrdinaryColors.heavier at he; dsimp only at he
  split at he
  · exact each true he
  · exact each false he

private theorem heavy_cap (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (c m : List Edge) (w : Weights) (v : Nat) :
    (OrdinarySubcubicSplit.row Prod.fst Prod.snd (heavyBag d X c m w) v).length≤3 := by
  unfold heavyBag OrdinaryColors.heavier; dsimp only
  split
  · exact rounded_cap d X ok c m true v
  · exact rounded_cap d X ok c m false v

private theorem exact_cap {k : Nat} (c : First n k) (v : Nat) :
    (OrdinarySubcubicSplit.row Prod.fst Prod.snd (edgeList (chosen c)) v).length≤k := by
  apply (row_le _ v).trans
  rw [selected_degree _ (projection c)]
  have one := List.nodup_iff_count_le_one.mp (List.nodup_range n) v
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left k one

def bags (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :=
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  OrdinarySubcubicSplit.fiveSimple Prod.fst Prod.snd C M (heavyBag (relaxed h c m) (chosen x) C M w)

/-- Concrete source theorem on arbitrary even order at least six. Only optimality
of the three input matchings and symmetry of the prices are supplied by the
caller. The five computed edge bags cover weight at least 4 OPT. Every
class has maximum degree two and has no repeated underlying city pair. -/
theorem source {n : Nat} (h : 5≤n) (even : n%2=0) (w : Weights) (sym : ∀ i j,w i j=w j i)
    (c : First n 2) (m : First n 1) (x : Perfect (network (relaxed h c m)) (required (relaxed h c m)))
    (co : OptimalFirst w c) (mo : OptimalFirst w m)
    (xo : ∀ z : Perfect (network (relaxed h c m)) (required (relaxed h c m)),
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) z ≤
      matchingWeight (fun e => OrdinaryRelaxedCover.price (relaxed h c m) w e.1 e.2) x) :
    let cs := bags h c m x w
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let o := OrdinaryBalancedCityDegree.rounded (relaxed h c m) (chosen x) C M []
    cs.length=5 ∧ cs.flatten.Perm (C++C++M++M++(o.whole++heavier w o.leftHalves o.rightHalves)) ∧
      (∀ k∈cs, k.Nodup ∧ ∀ v, (OrdinarySubcubicSplit.row Prod.fst Prod.snd k v).length≤2) ∧
      (∀ e∈cs.flatten, e.1<e.2 ∧ e.2<n) ∧
      4*cycleCost w (exact w (List.range n)).val ≤ edgeWeight w cs.flatten := by
  let d := relaxed h c m
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let r := heavyBag d (chosen x) C M w
  let cs := bags h c m x w
  obtain ⟨feas,opt⟩ := max_weight_factor (G:=network d) (b:=required d)
    (fun e => OrdinaryRelaxedCover.price d w e.1 e.2) x xo
  obtain ⟨five,part,coloring⟩ := OrdinarySubcubicSplit.five_simple_spec Prod.fst Prod.snd C M r
    (unique_list _) (unique_list _) (heavy_simple d _ C M w) (exact_cap c) (exact_cap m) (heavy_cap d _ feas C M w)
  change cs.flatten.Perm (C++C++M++M++r) at part
  have initial_shape (k : Nat) (f : First n k) (e : Edge) (he : e∈edgeList (chosen f)) : e.1<e.2 ∧ e.2<n := by
    refine ⟨edgeList_strict _ _ he,?_⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact ((OrdinaryInitialOptimization.complete n).right j).isLt
  have shape (e : Edge) (he : e∈cs.flatten) : e.1<e.2 ∧ e.2<n := by
    have mem := part.mem_iff.mp he
    simp only [List.mem_append] at mem
    rcases mem with (((hc|hc)|hm)|hm)|hr
    · exact initial_shape 2 c e hc
    · exact initial_shape 2 c e hc
    · exact initial_shape 1 m e hm
    · exact initial_shape 1 m e hm
    · exact heavy_shape d _ C M w e hr
  refine ⟨five,part,coloring,shape,?_⟩
  let t := exact w (List.range n)
  have hc : cycleCost w t.val ≤ edgeWeight w C :=
    cover_bound w sym _ (by simp; omega) _ (cover_max w c co)
  have hm : cycleCost w t.val ≤ 2*edgeWeight w M :=
    matching_bound w sym _ (by simpa using even) (by simp; omega) _ (matching_max w sym m mo)
  have hr : cycleCost w t.val ≤ edgeWeight w r :=
    OrdinaryBalancedCityDegree.rounded_price d w sym (chosen x) feas opt C M [] t
  have eq : edgeWeight w cs.flatten = edgeWeight w (C++C++M++M++r) := total_perm _ part
  simp only [show ∀ x y, edgeWeight w (x++y) = edgeWeight w x + edgeWeight w y from total_append _] at eq
  change 4*cycleCost w t.val ≤ edgeWeight w cs.flatten
  omega

end OrdinaryFiveSimpleSource
#print axioms OrdinaryFiveSimpleSource.round_simple
#print axioms OrdinaryFiveSimpleSource.source
