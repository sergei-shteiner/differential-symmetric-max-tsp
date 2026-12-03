import OrdinaryExteriorTriangleQuotaPrice

/-! A fourfold side of a tight physical triangle cannot incur the
four-three-three obstruction: the two odd sides are incident rounded
edges, so their common vertex has physical degree at least eight. -/
namespace OrdinaryExteriorTriangleFourCopies
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins)
open OrdinaryExteriorTriangleQuotaPrice (city side labelsReq)
open OrdinaryExteriorTriangleQuota (City Color)
open private side_cities distinct_side bag incidence from OrdinaryExteriorTriangleQuotaPrice
open private req_size from OrdinaryExteriorTriangleQuotaPrice
open private pair_capacity from OrdinaryUncoveredRimSource
open private on_rim from OrdinaryExteriorThroughTriangle
open scoped BigOperators
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

private theorem sum_three (d : City → Nat) (j f g : City) (fj : f≠j) (gj : g≠j) (fg : f≠g) :
    ∑ k,d k=d j+d f+d g := by
  have every : ∀j f g : City, f≠j → g≠j → f≠g → ({j,f,g} : Finset City)=univ := by decide
  rw [←every j f g fj gj fg]
  simp [Ne.symm fj,Ne.symm gj,fg,Nat.add_assoc]

private theorem filter_occurrences (L : List Edge) (P : Edge → Bool) (x : Edge) (hx : P x=true) :
    (L.filter P).count x=L.count x := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y=x
    · subst y; simp [List.filter_cons,hx,List.count_cons,ih]
    · cases py : P y <;> simp [List.filter_cons,py,List.count_cons,h,ih]

private theorem actual_sides {n : Nat} (u v z : Fin n) (H : List Edge) (valid : ∀e∈H,e.1<e.2)
    (e : Edge) (he : e∈innerBag H [u,v,z].toFinset) : ∃k : City,e=side u v z k := by
    let U := [u,v,z].toFinset
    have hmem := List.mem_filter.mp he
    have ends : e.1∈labels U ∧ e.2∈labels U := of_decide_eq_true hmem.2
    have loc (v' : Nat) (hv : v'∈labels U) : v'∈[u.val,v.val,z.val] := by
      obtain ⟨i,hi,eq⟩ := mem_image.mp hv
      exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,eq⟩
    have edgeIn := on_rim e [u.val,v.val,z.val] rfl (valid e hmem.1) (loc _ ends.1) (loc _ ends.2)
    change e∈[edge u.val v.val,edge v.val z.val,edge z.val u.val] at edgeIn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at edgeIn
    exact edgeIn.elim (fun h => ⟨2,h⟩) (fun h => h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩))

variable {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
  (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c) (B : Family n) (hu : [u,v,z].toFinset∈B)
  (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
  (tight : Tight (physicalBag h c m x w) [u,v,z].toFinset)
include hr hu bill tight

/-- At most one colour can force the endpoints of the fourfold side,
for all physical-source tight triangles with side counts 4,3,3. -/
theorem four_copies (j f g : City) (fj : f≠j) (gj : g≠j) (fg : f≠g)
    (copies : let I:=innerBag (physicalBag h c m x w) [u,v,z].toFinset
      I.count (side u v z j)=4 ∧ I.count (side u v z f)=3 ∧ I.count (side u v z g)=3) :
    (univ.filter (fun i => labelsReq u v z (fun k => pins [u,v,z].toFinset (ext k)) i=univ.erase j)).card≤1 := by
  let r := [u,v,z]; let U := r.toFinset; let H := physicalBag h c m x w; let I := innerBag H U
  let C := edgeList (chosen c); let M := edgeList (chosen m); let R := heavyBag (relaxed h c m) (chosen x) C M w
  let a := fun k => I.count (side u v z k)
  let d := fun k => (endpoints H).count (city u v z k)
  let req := labelsReq u v z (fun i => pins U (ext i))
  let forced := (univ.filter (fun i => req i=univ.erase j)).card
  change forced≤1
  change a j=4 ∧ a f=3 ∧ a g=3 at copies
  have ns := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have nd : [u.val,v.val,z.val].Nodup := ns.map Fin.val_injective
  have diff : u≠v ∧ u≠z ∧ v≠z := by simpa [r,and_assoc] using ns
  have card : U.card=3 := List.toFinset_card_of_nodup ns
  have ten : I.length=10 := by
    have := tight.2
    change I.length=5*(U.card-1) at this
    omega
  have sumD : ∑k,d k=24 := by
    have result := OrdinarySourceTightBoundary.physical h c m x w U tight
    rcases result with a|a|a <;> have size := a.1
    all_goals try omega
    have hand := handshake_fin U H
    change (∑v∈U,(endpoints H).count v.val)=2*I.length+boundary (labels U) H at hand
    have cardSum : (∑k,d k)=∑v∈U,(endpoints H).count v.val := by
      rw [Fin.sum_univ_three]
      simp [d,OrdinaryExteriorTriangleQuotaPrice.city,U,r,diff.1,diff.2.1,diff.2.2,Nat.add_assoc]
    rw [cardSum,hand,ten,a.2]
  have sides := actual_sides u v z H (fun e he => ((source_facts h c m x w).1 e he).1)
  have innerDegrees := (bag u v z nd w I sides).2.2
  have odd (k : City) (three : a k=3) : side u v z k∈R := by
    let e := side u v z k
    have member : e∈I := List.count_pos_iff.mp (by change 0<a k; omega)
    have exactCount := filter_occurrences H _ e (List.mem_filter.mp member).2
    change I.count e=(C++C++M++M++R).count e at exactCount
    simp only [List.count_append] at exactCount
    change I.count e=3 at three
    by_contra absent
    have unused : R.count e=0 := List.count_eq_zero.mpr absent
    omega
  have two : [(side u v z f),(side u v z g)].Subperm R := by
    apply List.Nodup.subperm
    · simp [((distinct_side _ _ _ nd).ne fg)]
    · simpa using And.intro (odd f copies.2.1) (odd g copies.2.2)
  have both : 2≤(endpoints R).count (city u v z j) := by
    obtain ⟨mid,order,sublist⟩ := two
    have sub : (endpoints [side u v z f,side u v z g]).Subperm (endpoints R) :=
      ⟨endpoints mid,order.flatMap_right (fun (e : Edge) => [e.1,e.2]),OrdinaryRainbowTriangleSwap.sub_ends sublist⟩
    have cnt := sub.count_le (city u v z j)
    change (endpoints [side u v z f]++endpoints [side u v z g]).count _≤_ at cnt
    simpa only [List.count_append,side_cities _ _ _ nd f j,side_cities _ _ _ nd g j,if_neg (Ne.symm fj),
      if_neg (Ne.symm gj)] using cnt
  have named : ∃y : Fin n,y.val=city u v z j := by
    fin_cases j <;> first | exact ⟨u,rfl⟩ | exact ⟨v,rfl⟩ | exact ⟨z,rfl⟩
  obtain ⟨y,hy⟩ := named
  have base {k : Nat} (p : First n k) : (endpoints (edgeList (chosen p))).count y.val=k := by
    rw [selected_degree _ (projection p),List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr y.isLt),Nat.mul_one]
  have ge : 8≤d j := by
    change 8≤(endpoints (C++C++M++M++R)).count (city u v z j)
    rw [←hy] at both ⊢
    have app (a b : List Edge) : (endpoints (a++b)).count y.val=(endpoints a).count y.val+(endpoints b).count y.val := by simp [endpoints]
    simp only [app,show (endpoints C).count y.val=2 from base c,show (endpoints M).count y.val=1 from base m]
    omega
  have used (k : City) (kj : k≠j) (three : a k=3) : forced+7≤d k := by
    have charge := incidence U B hu (city u v z k) H ext bill
    have sub : univ.filter (fun i => req i=univ.erase j) ⊆ univ.filter (fun i => city u v z k∈pins U (ext i)) := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      have site : k∈req i := by rw [hh]; simp [kj]
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp site).2⟩
    have leq := card_le_card sub
    have count := innerDegrees k
    change (endpoints I).count (city u v z k)+a k=I.length at count
    change _+(endpoints I).count (city u v z k)≤d k at charge
    change forced≤_ at leq
    have combined := (Nat.add_le_add_right leq _).trans charge
    change forced+(endpoints I).count (city u v z k)≤d k at combined
    omega
  rw [sum_three d j f g fj gj fg] at sumD
  have := used f fj copies.2.1; have := used g gj copies.2.2
  omega


/-- Every unpaid tight triangle has a five-copy side forced by one color,
with its other sides of multiplicity three and two. -/
theorem classification (slots : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) :
    let U := [u,v,z].toFinset
    let a := fun k => (innerBag (physicalBag h c m x w) U).count (side u v z k)
    let req := labelsReq u v z (fun k => pins U (ext k))
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext U ∨
      ∃j f g : City,f≠j ∧ g≠j ∧ f≠g ∧ a j=5 ∧ a f=3 ∧ a g=2 ∧
        (univ.filter (fun i => req i=univ.erase j)).card=1 := by
  let r := [u,v,z]; let U := r.toFinset; let H := physicalBag h c m x w; let I := innerBag H U
  let a := fun k => I.count (side u v z k)
  let ps := fun i => pins U (ext i)
  let req := labelsReq u v z ps
  have ns := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have nd : [u.val,v.val,z.val].Nodup := ns.map Fin.val_injective
  have cardinal : U.card=3 := List.toFinset_card_of_nodup ns
  have ten : I.length=10 := by
    have := tight.2
    change I.length=5*(U.card-1) at this
    omega
  have sides := actual_sides u v z H (fun e he => ((source_facts h c m x w).1 e he).1)
  obtain ⟨mass,value,degs⟩ := bag u v z nd w I sides
  have cap (j : City) : a j≤5 := ((List.filter_sublist ..).subperm.count_le _).trans
    (pair_capacity h c m x w (side u v z j))
  have portCap (j : City) : (univ.filter (fun i => j∈req i)).card+(10-a j)≤9 := by
    let atCity := city u v z j
    have same : univ.filter (fun i => j∈req i)=univ.filter (fun i => atCity∈pins U (ext i)) := by ext i; simp [req,labelsReq,atCity,ps]
    have charged := incidence U B hu atCity H ext bill
    have d := degs j
    change (endpoints I).count atCity+a j=I.length at d
    have count : 10-a j=(endpoints I).count atCity := by omega
    have named : ∃y : Fin n,y.val=atCity := by
      fin_cases j <;> first | exact ⟨u,rfl⟩ | exact ⟨v,rfl⟩ | exact ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := named
    rw [same,count]
    exact charged.trans (hy ▸ (source_facts h c m x w).2.2 y)
  by_cases assigned : OrdinaryExteriorTriangleQuota.Assigned req (fun j => 5-a j)
  · left
    have pay := OrdinaryExteriorTriangleQuotaPrice.labelled u v z ps a w cap assigned
    apply OrdinaryExteriorThroughTriangle.canPay c r hr rfl H w ext slots
    exact value.symm.le.trans pay
  · obtain ⟨j,f,g,fj,gj,fg,shape⟩ := (OrdinaryExteriorTriangleQuota.degree_nine_obstruction
      req a (mass.trans ten) cap (req_size _ _ _ nd ps slots) portCap).mp assigned
    rcases shape with ⟨aj,af,ag,k⟩|⟨aj,rest,k⟩
    · have small := four_copies h c m x w u v z hr B hu ext bill tight j f g fj gj fg ⟨aj,af,ag⟩
      change (univ.filter (fun i => req i=univ.erase j)).card≤1 at small
      omega
    · right
      rcases rest with ⟨af,ag⟩|⟨af,ag⟩
      · exact ⟨j,g,f,gj,fj,Ne.symm fg,aj,ag,af,k⟩
      · exact ⟨j,f,g,fj,gj,fg,aj,af,ag,k⟩

/-- For a tight physical triangle the only pair test still needed is
that no colour simultaneously requests the endpoints of a fivefold
side. This criterion applies to arbitrary prices and every actual
choice of feasible source factors. -/
theorem five_only (slots : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2)
    (five : ∀j : City,(innerBag (physicalBag h c m x w) [u,v,z].toFinset).count (side u v z j)=5 →
      (univ.filter (fun i => labelsReq u v z (fun k => pins [u,v,z].toFinset (ext k)) i=univ.erase j)).card=0) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  rcases classification h c m x w u v z hr B hu ext bill tight slots with paid|⟨j,_,_,_,_,_,num,_,_,one⟩
  · exact paid
  · exact False.elim (Nat.zero_ne_one ((five j num).symm.trans one))


end OrdinaryExteriorTriangleFourCopies
#print axioms OrdinaryExteriorTriangleFourCopies.four_copies
#print axioms OrdinaryExteriorTriangleFourCopies.five_only
#print axioms OrdinaryExteriorTriangleFourCopies.classification
