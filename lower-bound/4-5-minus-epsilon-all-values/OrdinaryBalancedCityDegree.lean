import OrdinaryBalancedRounding
import OrdinaryInitialOptimization

/-! Endpoint multiplicities of both balanced roundings, in the lists passed
to the path-coloring construction. Only active corners can supply the extra
incidence; a triangle's fourth label is padding, possibly shared by other
kites. -/
namespace OrdinaryBalancedCityDegree
open OrdinaryCoverGadgets OrdinaryCoverGraph OrdinaryCoverAssembly OrdinaryCoverCatalogue
open OrdinaryCoverDecode OrdinaryCoverOutput OrdinaryRelaxedCover OrdinaryBalancedRounding
open OrdinaryConstruction OrdinaryKiteCatalogue OrdinaryKiteCycles OrdinaryTourLift
open OrdinaryColors OrdinaryDual PathSplice TourAlgorithm Finset
open scoped BigOperators
variable {n : Nat}

def rounded (d : Data n) (X : TagSet d) (c m : List Edge) (classes : List Forest) : Output :=
  materialize d X (fun i => roundedPart (shape d i) (restrict X (some i)) true)
    (fun i => roundedPart (shape d i) (restrict X (some i)) false) c m classes

private def deg (v : Nat) (bag : List Edge) := (endpoints bag).count v

private theorem append_degree (v : Nat) (a b : List Edge) :
    deg v (a++b) = deg v a + deg v b := by simp [deg,endpoints]

private theorem pair_count (v a b : Fin n) : [(edge a.val b.val).1,(edge a.val b.val).2].count v.val =
    (if v=a then 1 else 0) + (if v=b then 1 else 0) := by
  have count_two (x y : Fin n) : [x.val,y.val].count v.val =
      (if v=x then 1 else 0) + (if v=y then 1 else 0) := by
    simp only [List.count_cons,List.count_nil,beq_iff_eq,Fin.val_inj]
    by_cases h : x=v <;> by_cases k : y=v <;> simp_all only [eq_comm (a:=v),if_pos,if_neg] <;> omega
  rcases le_total a.val b.val with ab|ba
  · simpa only [edge,min_eq_left ab,max_eq_right ab] using count_two a b
  · simpa only [edge,min_eq_right ba,max_eq_left ba,add_comm (if v=b then 1 else 0)] using count_two b a

private theorem map_degree {α : Type} (v : Nat) (f : α → Edge) (xs : List α) :
    deg v (xs.map f) = (xs.map fun a => [(f a).1,(f a).2].count v).sum := by
  induction xs with
  | nil => simp [deg,endpoints]
  | cons a xs ih =>
    change ([_,_] ++ endpoints (xs.map f)).count _ = _ + _
    rw [List.count_append]; exact congrArg (_+·) ih

private theorem plain_degree (d : Data n) (X : TagSet d) (v : Fin n) :
    deg v.val (plainBag (plain d) (plains d) X) = load (plain d) (restrict X none) v := by
  let chosen := (plains d).filter fun a => decide (a ∈ restrict X none)
  have full : (plains d).toFinset=univ := sort_toFinset _ _
  have listed (a : P d) : a∈plains d := List.mem_toFinset.mp (full ▸ mem_univ a)
  have eq : chosen.toFinset=restrict X none := by ext a; simp [chosen,listed]
  have nd : (plains d).Nodup := sort_nodup _ _
  change deg v.val (chosen.map (plainEdge (plain d))) = ∑ e ∈ restrict X none, degreeAt (plain d) v e
  rw [map_degree,←eq,List.sum_toFinset _ (nd.filter _)]
  congr 1; apply List.map_congr_left; intro a _
  exact pair_count v _ _

private theorem kite_degree (d : Data n) (v : Fin n) (ps : K d → List (Fin 6)) :
    deg v.val (kiteBag (shape d) (city d) (indices d) ps) =
      ∑ i, deg v.val ((ps i).map (kiteEdge (shape d i) (city d i))) := by
  have full : (indices d).toFinset=univ := sort_toFinset (·≤·) (univ : Finset (K d))
  have distinct : (indices d).Nodup := sort_nodup (·≤·) (univ : Finset (K d))
  rw [←full,List.sum_toFinset _ distinct]
  unfold kiteBag
  generalize indices d = ls
  induction ls with
  | nil => simp [deg,endpoints]
  | cons i ls ih => simp only [List.flatMap_cons,append_degree,List.map_cons,List.sum_cons,ih]

theorem live_ids (k : Kite) (X : Finset Tag) (side : Bool) :
    ∀ e∈whole k X ++ roundedPart k X side, e.val < (edges k).length := by
  intro e he
  by_contra outside
  have z : multiplicity k X e=0 := by simp [multiplicity,weightedPorts,outside,count]
  rcases List.mem_append.mp he with wh|ha
  · have := (List.mem_filter.mp wh).2; simp [z] at this
  · have := (List.mem_filter.mp ((List.mem_filter.mp ha).1)).2; simp [z] at this

private theorem slot_ends : ∀ (k : Kite) (e : Fin 6), e.val < (edges k).length →
    (endsOf k e).1.val<order k ∧ (endsOf k e).2.val<order k ∧ (endsOf k e).1≠(endsOf k e).2 := by
  intro k; cases k <;> decide

private def owner (d : Data n) (v : Fin n) (i : K d) (u : Fin 4) :=
  u.val < order (shape d i) ∧ city d i u = v

private theorem empty_row (d : Data n) (v : Fin n) (i : K d) (es : List (Fin 6))
    (live : ∀ e∈es, e.val < (edges (shape d i)).length) (no : ∀ u, ¬owner d v i u) :
    deg v.val (es.map (kiteEdge (shape d i) (city d i)))=0 := by
  rw [map_degree]
  apply List.sum_eq_zero
  intro k hk
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
  obtain ⟨l,r,_⟩ := slot_ends _ e (live _ he)
  rw [kiteEdge,pair_count]
  exact (by simp [show v≠city d i (endsOf (shape d i) e).1 from fun eq => no _ ⟨l,eq.symm⟩,
    show v≠city d i (endsOf (shape d i) e).2 from fun eq => no _ ⟨r,eq.symm⟩])

private theorem own_row (d : Data n) (v : Fin n) (i : K d) (u : Fin 4) (own : owner d v i u)
    (es : List (Fin 6)) (live : ∀ e∈es, e.val < (edges (shape d i)).length) :
    deg v.val (es.map (kiteEdge (shape d i) (city d i))) = incidences (shape d i) u es := by
  rcases own with ⟨_,rfl⟩
  have iff (r : Fin 4) : city d i u = city d i r ↔ u=r := (label_injective d.large d.cycles d.mark d.unique i).eq_iff
  rw [map_degree]
  induction es with
  | nil => simp [incidences]
  | cons e es ih =>
    have he := live e (by simp)
    have diff := (slot_ends _ e he).2.2
    have tail := ih (fun f hf => live f (by simp [hf]))
    have bit_once : ∀ a b q : Fin 4, a≠b →
        (if q=a then 1 else 0) + (if q=b then 1 else 0) = (if (a==q || b==q) then 1 else 0 : Nat) := by decide
    have head : [(kiteEdge (shape d i) (city d i) e).1,(kiteEdge (shape d i) (city d i) e).2].count (city d i u).val =
        (if touches (shape d i) u e then 1 else 0) := by
      simp only [kiteEdge,pair_count,iff,touches,decide_eq_true he,Bool.true_and]
      exact bit_once _ _ _ diff
    simp only [List.map_cons,List.sum_cons,head,tail]
    simp only [incidences,List.filter_cons]
    split <;> simp [*,Nat.add_comm]

theorem check_local (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (i : K d) : check (shape d i) (OrdinaryCoverGraph.decode (shape d i) (restrict X (some i)))=true := by
  apply decode_valid
  have feasible : Feasible (network d) (required d) (select (restrict X)) := by rwa [select_restrict]
  intro a
  have eq := ((feasible_iff ..).mp feasible).2 (some i) a
  apply Eq.trans _ eq
  apply sum_congr rfl
  intro t _
  let lift : Local → Fin n ⊕ Fin 18 := fun q => match q with
    | .inl u => .inl (city d i u)
    | .inr b => .inr b
  have same (q : Local) : ((Sum.inr a : Local)=q) ↔ (Sum.inr a : Fin n ⊕ Fin 18) = lift q := by
    cases q <;> simp [lift]
  let g := OrdinaryCoverGraph.graph (shape d i)
  change (if Sum.inr a=g.left t then 1 else 0) + (if Sum.inr a=g.right t then 1 else 0) =
    (if Sum.inr a=lift (g.left t) then 1 else 0) + (if Sum.inr a=lift (g.right t) then 1 else 0)
  simp only [←same]

private theorem parts_sum (d : Data n) (X : TagSet d) (v : Fin n) (s : Bool)
    (c m : List Edge) (classes : List Forest) :
    let o := rounded d X c m classes
    deg v.val (o.whole ++ if s then o.leftHalves else o.rightHalves) =
      load (plain d) (restrict X none) v + ∑ i, deg v.val
        (((whole (shape d i) (restrict X (some i))) ++ roundedPart (shape d i) (restrict X (some i)) s).map
          (kiteEdge (shape d i) (city d i))) := by
  cases s <;>
    simp only [rounded,materialize,output,Bool.false_eq_true,if_false,if_true,
      append_degree,plain_degree,kite_degree,List.map_append,sum_add_distrib,add_assoc]

/-- The city-level lists partition every singly represented edge copy,
and have the same number of edges. -/
theorem balanced_halves (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (c m : List Edge) (classes : List Forest) :
    let o := rounded d X c m classes
    o.leftHalves.length = o.rightHalves.length ∧ (o.leftHalves ++ o.rightHalves).Perm
      (kiteBag (shape d) (city d) (indices d) (fun i => single (shape d i) (restrict X (some i)))) := by
  let half i s := (roundedPart (shape d i) (restrict X (some i)) s).map (kiteEdge (shape d i) (city d i))
  let full i := (single (shape d i) (restrict X (some i))).map (kiteEdge (shape d i) (city d i))
  change ((indices d).flatMap (half · true)).length = ((indices d).flatMap (half · false)).length ∧
    ((indices d).flatMap (half · true) ++ (indices d).flatMap (half · false)).Perm ((indices d).flatMap full)
  generalize indices d = ls
  induction ls with
  | nil => simp
  | cons i ls ih =>
    have len : (half i true).length=(half i false).length := by
      simpa only [half,List.length_map] using equal_sizes (shape d i) (restrict X (some i)) (check_local d X ok i)
    have both : (half i true ++ half i false).Perm (full i) := by
      simpa only [List.map_append,half,full] using (partition (shape d i) (restrict X (some i))).map
        (kiteEdge (shape d i) (city d i))
    let l := ls.flatMap (half · true)
    let r := ls.flatMap (half · false)
    have reorder := ((List.perm_append_comm (l₁:=l) (l₂:=half i false)).append_right r).append_left (half i true)
    constructor
    · simp [len,ih.1]
    · apply List.Perm.trans _ (both.append ih.2)
      simpa only [List.flatMap_cons,List.append_assoc,l,r] using reorder

/-- The heavier of the same two degree-bounded roundings dominates every
tour when the relaxed factor maximizes its objective. -/
theorem rounded_price (d : Data n) (w : Weights) (sym : ∀ i j,w i j=w j i) (X : TagSet d)
    (ok : Feasible (network d) (required d) X)
    (best : ∀ Y : TagSet d, Feasible (network d) (required d) Y → value d w Y ≤ value d w X)
    (c m : List Edge) (classes : List Forest) (t : Tour (List.range n)) :
    let o := rounded d X c m classes
    cycleCost w t.val ≤ edgeWeight w (o.whole ++ OrdinaryColors.heavier w o.leftHalves o.rightHalves) := by
  let o := rounded d X c m classes
  have two := (dominates d w sym X ok best _ _ (fun i => partition (shape d i) (restrict X (some i))) c m classes).2 t
  change 2*cycleCost w t.val ≤ 2*edgeWeight w o.whole + edgeWeight w o.leftHalves + edgeWeight w o.rightHalves at two
  have heavy := round_half_edges w o.whole o.leftHalves o.rightHalves
  change cycleCost w t.val ≤ edgeWeight w (o.whole ++ OrdinaryColors.heavier w o.leftHalves o.rightHalves)
  omega

/-- At every actual city both lists built by the balanced split have degree
at most three, counting identical edge copies separately. -/
theorem rounded_degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (c m : List Edge) (classes : List Forest) (side : Bool) (v : Fin n) :
    let o := rounded d X c m classes
    (endpoints (o.whole ++ if side then o.leftHalves else o.rightHalves)).count v.val ≤ 3 := by
  change deg v.val _ ≤ 3
  rw [parts_sum]
  let ps (i : K d) := whole (shape d i) (restrict X (some i)) ++ roundedPart (shape d i) (restrict X (some i)) side
  let localD (i : K d) := deg v.val ((ps i).map (kiteEdge (shape d i) (city d i)))
  let selectedD (i : K d) (u : Fin 4) := count (selected (restrict X (some i))) (rowTags (shape d i) (.inl u))
  let p := load (plain d) (restrict X none) v
  change p + ∑ i, localD i ≤ 3
  have global := (OrdinaryRelaxedCover.valid d X ok).1 v
  change p + ∑ i, ∑ u, (if city d i u=v then selectedD i u else 0) = 2 at global
  have live i (e : Fin 6) (he : e∈ps i) := live_ids (shape d i) (restrict X (some i)) side e he
  by_cases someOwner : ∃ i u, owner d v i u
  · obtain ⟨i,u,here⟩ := someOwner
    have away (j : K d) (ne : j≠i) : localD j=0 := by
      apply empty_row _ _ _ _ (live j)
      intro q other
      exact ne (disjoint d.large d.cycles d.mark d.unique j i q u other.1 here.1 (other.2.trans here.2.symm))
    rw [sum_eq_single i (fun j _ ne => away j ne) (by simp)]
    have localEq : localD i=incidences (shape d i) u (ps i) := own_row _ _ _ _ here _ (live i)
    have incidentBound := corner_degree (shape d i) (restrict X (some i)) (check_local d X ok i) side u
    have inc : incidences (shape d i) u (ps i) ≤ selectedD i u + 1 := by
      simpa only [ps,incidences,List.filter_append,List.length_append,selectedD] using incidentBound
    have cornerLe : (if city d i u=v then selectedD i u else 0) ≤
        ∑ q, (if city d i q=v then selectedD i q else 0) := single_le_sum (f:=fun q => if city d i q=v then selectedD i q else 0) (fun _ _ => Nat.zero_le _) (mem_univ u)
    have kiteLe : (∑ q, (if city d i q=v then selectedD i q else 0)) ≤
        ∑ j, ∑ q, (if city d j q=v then selectedD j q else 0) :=
      single_le_sum (f:=fun j => ∑ q, if city d j q=v then selectedD j q else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [if_pos here.2] at cornerLe
    omega
  · have allZero : ∑ i, localD i=0 := by
      apply sum_eq_zero
      intro i _
      exact empty_row _ _ _ _ (live i) (fun u yes => someOwner ⟨i,u,yes⟩)
    omega

/-- Literal maximum-degree bound for the multigraph supplied to five-color
decomposition. The heavier half is chosen using the original edge weights. -/
theorem source_degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (cs : List (List Nat)) (spans : cs.flatten.Perm (List.range n)) (m : List Edge)
    (perfect : (endpoints m).Perm (List.range n)) (classes : List Forest) (w : Weights) (v : Fin n) :
    let o := rounded d X (cs.flatMap circuit) m classes
    (endpoints (o.cover ++ o.cover ++ o.matching ++ o.matching ++
      (o.whole ++ OrdinaryColors.heavier w o.leftHalves o.rightHalves))).count v.val ≤ 9 := by
  let o := rounded d X (cs.flatMap circuit) m classes
  have one : (List.range n).count v.val=1 := by
    simp [List.count_eq_of_nodup (List.nodup_range n),v.isLt]
  have C : deg v.val o.cover=2 := by
    change (endpoints (cs.flatMap circuit)).count _=2
    rw [OrdinaryInitialOptimization.cover_incidence,spans.count_eq,one]
  have M : deg v.val o.matching=1 := (perfect.count_eq v.val).trans one
  have R : deg v.val (o.whole ++ OrdinaryColors.heavier w o.leftHalves o.rightHalves) ≤ 3 := by
    unfold OrdinaryColors.heavier
    split
    · exact rounded_degree d X ok _ m classes true v
    · exact rounded_degree d X ok _ m classes false v
  change deg v.val (o.cover ++ o.cover ++ o.matching ++ o.matching ++ (o.whole ++ OrdinaryColors.heavier w o.leftHalves o.rightHalves)) ≤ 9
  rw [append_degree,append_degree,append_degree,append_degree,C,M]
  omega

/-- Exact projected degree after identifying the one active kite corner
at a city. A triangle's fourth, unused label is ignored. -/
theorem readout (d : Data n) (X : TagSet d) (c m : List Edge) (classes : List Forest) (side : Bool) (v : Fin n) :
    let o := rounded d X c m classes
    let degree := (endpoints (o.whole ++ if side then o.leftHalves else o.rightHalves)).count v.val
    let p := load (plain d) (restrict X none) v
    (∀ (i : K d) (u : Fin 4), u.val < order (shape d i) → city d i u=v → degree=p+incidences (shape d i) u
      (whole (shape d i) (restrict X (some i)) ++ roundedPart (shape d i) (restrict X (some i)) side)) ∧
    ((∀ (i : K d) (u : Fin 4), u.val < order (shape d i) → city d i u≠v) → degree=p) := by
  let ps (i : K d) := whole (shape d i) (restrict X (some i)) ++ roundedPart (shape d i) (restrict X (some i)) side
  let contribution (i : K d) := deg v.val ((ps i).map (kiteEdge (shape d i) (city d i)))
  have online (i : K d) (e : Fin 6) (he : e∈ps i) := live_ids (shape d i) (restrict X (some i)) side e he
  have split := parts_sum d X v side c m classes
  dsimp only at split ⊢
  change _ = _ + ∑ i, contribution i at split
  constructor
  · intro i u active hv
    have own : owner d v i u := ⟨active,hv⟩
    have other (j : K d) (ne : j≠i) : contribution j=0 := by
      apply empty_row _ _ _ _ (online j)
      intro r hr
      exact ne (disjoint d.large d.cycles d.mark d.unique j i r u hr.1 active (hr.2.trans hv.symm))
    rw [sum_eq_single i (fun j _ ne => other j ne) (by simp)] at split
    exact split.trans (congrArg (_+·) (own_row _ _ _ _ own _ (online i)))
  · intro none
    have zero : ∑ i,contribution i=0 := sum_eq_zero (fun i _ => empty_row _ _ _ _ (online i)
      (fun r hr => none i r hr.1 hr.2))
    simpa [zero] using split

end OrdinaryBalancedCityDegree
#print axioms OrdinaryBalancedCityDegree.balanced_halves
#print axioms OrdinaryBalancedCityDegree.rounded_price
#print axioms OrdinaryBalancedCityDegree.rounded_degree
#print axioms OrdinaryBalancedCityDegree.source_degree
