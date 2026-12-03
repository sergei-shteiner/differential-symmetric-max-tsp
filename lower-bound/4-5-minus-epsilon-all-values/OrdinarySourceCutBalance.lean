import OrdinaryBalancedCityDegree
import OrdinaryCutDensityKite
import OrdinaryFiveSimpleSource

/-! Projected degree of the actual balanced relaxed cover on an arbitrary
set of physical cities. A partially included marked triangle or square can
contribute at most two units of degree above the target two. -/
namespace OrdinarySourceCutBalance
open OrdinaryColors OrdinaryConstruction OrdinaryCoverGadgets OrdinaryCoverGraph
  OrdinaryCoverAssembly OrdinaryCoverCatalogue OrdinaryCoverDecode OrdinaryCoverOutput
  OrdinaryRelaxedCover OrdinaryBalancedRounding OrdinaryKiteCatalogue OrdinaryKiteCycles
  OrdinaryTourLift OrdinaryDual OrdinaryFourPortDecode OrdinaryBalancedCityDegree Finset
open scoped BigOperators
variable {n : Nat}

def body (d : Data n) (i : K d) := (d.cycles.get i.val).toFinset

def partialCount (d : Data n) (U : Finset (Fin n)) :=
  (univ.filter fun i : K d => ((body d i) ∩ U).Nonempty ∧ ((body d i) \ U).Nonempty).card

def roundedBag (d : Data n) (X : TagSet d) (side : Bool) :=
  let o := OrdinaryBalancedCityDegree.rounded d X [] [] []
  o.whole ++ if side then o.leftHalves else o.rightHalves

def roundedDegree (d : Data n) (X : TagSet d) (side : Bool) (v : Fin n) := (endpoints (roundedBag d X side)).count v.val

private def active (k : Kite) : Finset (Fin 4) := univ.filter (fun q => q.val<order k)

private theorem order_eq (d : Data n) (i : K d) : order (shape d i) = (d.cycles.get i.val).length := by
  rcases i.property.2 with three|four
  · change order (if _ then Kite.triangle else Kite.square)=_
    rw [if_pos (show (members d.cycles d.mark i).length=3 from three),three]; rfl
  · change order (if _ then Kite.triangle else Kite.square)=_
    rw [if_neg (show (members d.cycles d.mark i).length≠3 from fun x => by change (d.cycles.get i.val).length=3 at x; omega),four]; rfl

private theorem body_image (d : Data n) (i : K d) : body d i=(active (shape d i)).image (city d i) := by
  ext v
  have ord := order_eq d i
  have bound : order (shape d i)≤4 := by cases shape d i <;> decide
  constructor
  · intro hv
    obtain ⟨j,hj,entry⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    let q : Fin 4 := ⟨j,by omega⟩
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,by dsimp [q]; omega⟩,?_⟩
    dsimp only [OrdinaryRelaxedCover.city,label,members,q]
    rw [dif_pos hj]; exact entry
  · intro hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have hl := (mem_filter.mp hq).2
    have hl' : q.val<(members d.cycles d.mark i).length := by change q.val<(d.cycles.get i.val).length; omega
    apply List.mem_toFinset.mpr
    simp only [OrdinaryRelaxedCover.city,label,dif_pos hl']; exact List.getElem_mem ..

private theorem active_size (k : Kite) : (active k).card=order k := by cases k <;> decide

private theorem body_size (d : Data n) (i : K d) : (body d i).card=order (shape d i) := by
  rw [body_image,card_image_of_injective _ (label_injective d.large d.cycles d.mark d.unique i),active_size]

theorem own_unique (d : Data n) {i j : K d} {v : Fin n} (a : v∈body d i) (b : v∈body d j) : i=j := by
  rw [body_image] at a b
  obtain ⟨u,hu,vu⟩ := mem_image.mp a
  obtain ⟨q,hq,vq⟩ := mem_image.mp b
  exact disjoint d.large d.cycles d.mark d.unique i j u q (mem_filter.mp hu).2 (mem_filter.mp hq).2 (vu.trans vq.symm)

/-- Outside every marked cycle the rounded graph has degree exactly two. -/
theorem outside_degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (v : Fin n) (away : ∀ i,v∉body d i) : roundedDegree d X side v=2 := by
  have absent (i : K d) (q : Fin 4) (activeQ : q.val<order (shape d i)) : city d i q≠v := by
    intro eq; apply away i; rw [body_image]; exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,activeQ⟩,eq⟩
  have exactRead := (readout d X [] [] [] side v).2 absent
  have global := (OrdinaryRelaxedCover.valid d X ok).1 v
  have zero (i : K d) (q : Fin 4) :
      (if city d i q=v then count (selected (restrict X (some i))) (rowTags (shape d i) (.inl q)) else 0)=0 := by
    by_cases h : q.val<order (shape d i)
    · simp [absent i q h]
    · have unused : ∀ (k : Kite) (u : Fin 4), ¬u.val<order k → rowTags k (.inl u)=[] := by intro k; cases k <;> decide
      simp [unused _ _ h,count]
  change _ + ∑ i, ∑ q, (if city d i q=v then count (selected (restrict X (some i))) (rowTags (shape d i) (.inl q)) else 0) = 2 at global
  simp only [zero,sum_const_zero,add_zero] at global
  exact exactRead.trans global

private theorem twice (k : Kite) (es : List (Fin 6)) (live : ∀ e∈es,e.val<(edges k).length) :
    ∑ q ∈ active k, incidences k q es=2*es.length := by
  have one : ∀ (sh : Kite) (e : Fin 6), e.val<(edges sh).length →
      (∑ q ∈ active sh, if touches sh q e then 1 else 0 : Nat)=2 := by intro sh; cases sh <;> decide
  induction es with
  | nil => simp [incidences]
  | cons e es ih =>
    have row (q : Fin 4) : incidences k q (e::es) = (if touches k q e then 1 else 0) + incidences k q es := by
      cases h : touches k q e <;> simp [incidences,List.filter_cons,h,Nat.add_comm]
    simp only [row,sum_add_distrib,one k e (live e (by simp)),ih (fun f hf => live f (by simp [hf])),List.length_cons]; omega

/-- Both roundings conserve total degree on every entire marked cycle,
counting all actual incident edges, including selected external plain edges. -/
theorem whole_balance (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (i : K d) : ∑ v ∈ body d i, roundedDegree d X side v=2*(body d i).card := by
  let k := shape d i
  let Z := restrict X (some i)
  let rs := whole k Z ++ roundedPart k Z side
  have localEq (q : Fin 4) (hq : q∈active k) : roundedDegree d X side (city d i q)=
      (atCity d X (city d i q)).length + incidences k q rs := by
    rw [atCity_length]; exact (readout d X [] [] [] side (city d i q)).1 i q (mem_filter.mp hq).2 rfl
  have countEq := twice k rs (live_ids k Z side)
  have same := equal_sizes k Z (check_local d X ok i)
  have half := (partition k Z).length_eq
  have mass := selected_mass k Z
  simp only [List.length_append] at half
  have selectedCount : 2*rs.length=count (selected Z) (slots k) := by
    dsimp only [rs]; rw [List.length_append]; cases side <;> omega
  have out := OrdinaryCutDensityKite.exterior_balance d X ok i
  change (∑ q, if q.val < order k then (atCity d X (city d i q)).length else 0)+count (selected Z) (slots k)=2*order k at out
  rw [body_size,body_image,sum_image (fun _ _ _ _ eq => label_injective d.large d.cycles d.mark d.unique i eq),sum_congr rfl localEq,sum_add_distrib,countEq,selectedCount]
  simpa only [active,sum_filter] using out

private theorem local_cut {α : Type} [DecidableEq α] (K U : Finset α) (fee : α→Int)
    (size : K.card≤4) (each : ∀ v∈K, -2≤fee v ∧ fee v≤1) (balance : ∑ v∈K,fee v=0) :
    ∑ v∈K ∩ U, fee v ≤ if (K∩U).Nonempty ∧ (K\U).Nonempty then 2 else 0 := by
  let A := K∩U
  let B := K\U
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by intro v hv hb; exact (mem_sdiff.mp hb).2 (mem_inter.mp hv).2)
  have un : A∪B=K := by ext v; simp [A,B]; tauto
  have total : (∑v∈A,fee v)+(∑v∈B,fee v)=0 := by rw [←sum_union dis,un,balance]
  have nums : A.card+B.card=K.card := by rw [←card_union_of_disjoint dis,un]
  by_cases a : A.Nonempty
  · by_cases b : B.Nonempty
    · have small : (∑v∈A,fee v)≤(A.card:Int) := by
        simpa using sum_le_sum (s:=A) (g:=fun _ => (1:Int)) (fun v hv => (each v (mem_inter.mp hv).1).2)
      have rem : -2*(B.card:Int)≤∑v∈B,fee v := by
        simpa [mul_comm] using sum_le_sum (s:=B) (f:=fun _ => (-2:Int)) (fun v hv => (each v (mem_sdiff.mp hv).1).1)
      change (∑v∈A,fee v)≤ if A.Nonempty ∧ B.Nonempty then 2 else 0
      rw [if_pos ⟨a,b⟩]; omega
    · have empty := not_nonempty_iff_eq_empty.mp b
      change (∑v∈A,fee v)≤ if A.Nonempty ∧ B.Nonempty then 2 else 0
      simp [b,empty] at total ⊢; omega
  · have empty := not_nonempty_iff_eq_empty.mp a
    change (∑v∈A,fee v)≤ if A.Nonempty ∧ B.Nonempty then 2 else 0
    simp [empty]

/-- The imbalance is supported on the actual marked cycles, separately. -/
theorem decomposition (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (U : Finset (Fin n)) :
    (∑v∈U, ((roundedDegree d X side v:Int)-2)) =
      ∑i : K d, ∑v∈(body d i)∩U, ((roundedDegree d X side v:Int)-2) := by
  let fee (v : Fin n) := (roundedDegree d X side v:Int)-2
  have parts (v : Fin n) : fee v=∑i : K d, if v∈body d i then fee v else 0 := by
    by_cases some : ∃i,v∈body d i
    · obtain ⟨i,hi⟩ := some
      rw [sum_eq_single i (fun j _ ne => if_neg (fun hj => ne (own_unique d hj hi))) (by simp),if_pos hi]
    · have none : ∀i,v∉body d i := fun i hi => some ⟨i,hi⟩
      simp [none,fee,outside_degree d X ok side v none]
  have regroup (i : K d) : (∑v∈U, if v∈body d i then fee v else 0)=∑v∈(body d i)∩U,fee v := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl); ext v; simp [and_comm]
  change (∑v∈U,fee v)=_
  calc
    _ = ∑v∈U, ∑i : K d, if v∈body d i then fee v else 0 := sum_congr rfl (fun v _ => parts v)
    _ = ∑i : K d, ∑v∈(body d i)∩U,fee v := by rw [sum_comm]; exact sum_congr rfl (fun i _ => regroup i)

/-- A signed excess counts deficits as well as surpluses. The bound is two
per partial kite even when the rounding with larger weight is selected. -/
theorem cut_balance (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (U : Finset (Fin n)) :
    (∑v∈U, ((roundedDegree d X side v:Int)-2)) ≤ 2*(partialCount d U:Int) := by
  let fee (v : Fin n) := (roundedDegree d X side v:Int)-2
  have bound (i : K d) : (∑v∈(body d i)∩U,fee v) ≤
      if ((body d i)∩U).Nonempty ∧ ((body d i)\U).Nonempty then 2 else 0 := by
    apply local_cut
    · rw [body_size]; cases shape d i <;> decide
    · intro v _; have deg := rounded_degree d X ok [] [] [] side v
      change roundedDegree d X side v≤3 at deg; dsimp [fee]; omega
    · have eq := whole_balance d X ok side i
      have congr : (∑v∈body d i,(roundedDegree d X side v:Int))=2*((body d i).card:Int) := by exact_mod_cast eq
      simp only [fee,sum_sub_distrib,sum_const,nsmul_eq_mul]; omega
  rw [decomposition d X ok side U]
  exact (sum_le_sum (fun i _ => bound i)).trans_eq (by simp [partialCount,←sum_filter,mul_comm])

/-- Endpoint counts, without signed conversions at the interface. -/
theorem cut_degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) (U : Finset (Fin n)) : ∑ v∈U, roundedDegree d X side v ≤ 2*U.card+2*partialCount d U := by
  have signed := cut_balance d X ok side U
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at signed
  have integral : (∑v∈U,(roundedDegree d X side v:Int)) ≤ 2*(U.card:Int)+2*(partialCount d U:Int) := by omega
  exact_mod_cast integral

/-- The degree sum on all physical cities is exactly twice their number. -/
theorem total_degree (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (side : Bool) : ∑v : Fin n, roundedDegree d X side v=2*n := by
  have all := decomposition d X ok side univ
  have each (i : K d) : (∑v∈body d i, ((roundedDegree d X side v:Int)-2))=0 := by
    have localEq : (∑v∈body d i,(roundedDegree d X side v:Int))=2*((body d i).card:Int) := by exact_mod_cast whole_balance d X ok side i
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]; omega
  simp only [inter_univ,each,sum_const_zero,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at all
  have integral : (∑v : Fin n,(roundedDegree d X side v:Int))=2*(n:Int) := by omega
  exact_mod_cast integral

open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline TourAlgorithm

/-- The actual weighted choice of rounded city edges, for all choices of
input factors (in particular, the three optimizing source factors). -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) (U : Finset (Fin n)) :
    let d := relaxed h c m
    let o := OrdinaryBalancedCityDegree.rounded d (chosen x) (edgeList (chosen c)) (edgeList (chosen m)) []
    let deg := fun v : Fin n => (endpoints (o.whole++OrdinaryColors.heavier w o.leftHalves o.rightHalves)).count v.val
    (∑v∈U,deg v) ≤ 2*U.card + 2*partialCount d U ∧ (∑v : Fin n,deg v)=2*n := by
  let d := relaxed h c m
  let X := chosen x
  let o := OrdinaryBalancedCityDegree.rounded d X (edgeList (chosen c)) (edgeList (chosen m)) []
  let fs := projection x
  change (∑v∈U,(endpoints (o.whole++OrdinaryColors.heavier w o.leftHalves o.rightHalves)).count v.val)≤_ ∧ _
  unfold OrdinaryColors.heavier
  split
  · exact ⟨cut_degree d X fs true U,total_degree d X fs true⟩
  · exact ⟨cut_degree d X fs false U,total_degree d X fs false⟩


end OrdinarySourceCutBalance
#print axioms OrdinarySourceCutBalance.outside_degree
#print axioms OrdinarySourceCutBalance.whole_balance
#print axioms OrdinarySourceCutBalance.cut_balance
#print axioms OrdinarySourceCutBalance.cut_degree
#print axioms OrdinarySourceCutBalance.total_degree
#print axioms OrdinarySourceCutBalance.physical
