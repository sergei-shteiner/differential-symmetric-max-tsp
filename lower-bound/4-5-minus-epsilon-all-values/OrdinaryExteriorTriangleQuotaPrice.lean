import OrdinaryExteriorThroughTriangle
import OrdinaryExteriorTriangleQuota

/-! Read the three triangle capacities, the pinned cities and the weight
of each actual physical occurrence from the original labelled instance. -/
namespace OrdinaryExteriorTriangleQuotaPrice
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightQuotient OrdinarySourceForestDensity OrdinarySourceTightSets OrdinarySourceOrientation
  OrdinarySourceTightPacking OrdinaryTightRainbowRequests OrdinaryTightKiteGuarantee OrdinaryFiveSimpleSource
  OrdinaryColors TourAlgorithm PathSplice Finset
open OrdinaryUncoveredRimSource (innerBag)
open OrdinaryExteriorThroughPorts (pins pin_mem)
open OrdinaryExteriorThroughTriangle (rowValue price)
open OrdinaryExteriorTriangleQuota (City Color Requests Assigned)
open private on_rim from OrdinaryExteriorThroughTriangle
open private sum_bound outside from OrdinaryTightRainbowRequests
open private pair_capacity from OrdinaryUncoveredRimSource
open scoped BigOperators
variable {n : Nat}
attribute [local instance 2000] instBEqOfDecidableEq
local instance : LawfulBEq Edge where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
set_option maxHeartbeats 1500000

def city (u v z : Nat) : City → Nat := ![u,v,z]
def side (u v z : Nat) (i : City) := edge (city u v z (i+1)) (city u v z (i+2))
def labelsReq (u v z : Nat) (ps : Color → List Nat) (i : Color) : Finset City :=
  univ.filter (fun j => city u v z j∈ps i)

def forced (u v z : Nat) (ps : Color → List Nat) (I : List Edge) :=
  ∀j,(univ.filter (fun i => labelsReq u v z ps i=univ.erase j)).card≤5-I.count (side u v z j)

/-- The assigned omitted edge never deletes a required endpoint. Its
complementary two edges give one of the three explicit possible scores. -/
theorem labelled (u v z : Nat) (ps : Color → List Nat) (a : City → Nat) (w : Weights)
    (cap : ∀j,a j≤5) (assign : Assigned (labelsReq u v z ps) (fun j => 5-a j)) :
    ∑j,(a j:Int)*w (side u v z j).1 (side u v z j).2 ≤ ∑i,rowValue w [u,v,z] (ps i) := by
  obtain ⟨f,free,multiplicity⟩ := assign
  let cost (j : City) := w (side u v z j).1 (side u v z j).2
  rw [← OrdinaryExteriorTriangleQuota.weight f a cost cap multiplicity]
  apply sum_le_sum
  intro i _
  have no : city u v z (f i)∉ps i := by simpa [labelsReq] using free i
  have best := OrdinaryExteriorThroughTriangle.middle_scores w u v z (ps i)
  rw [Fin.sum_univ_three]
  rcases (show ∀j : City,j=0 ∨ j=1 ∨ j=2 from by decide) (f i) with h|h|h <;> rw [h] at no ⊢
  · change u∉ps i at no
    simpa [cost,side,city,OrdinaryExteriorThroughTriangle.price,add_comm] using best.1 no
  · change v∉ps i at no
    simpa [cost,side,city,OrdinaryExteriorThroughTriangle.price,add_comm] using best.2.1 no
  · change z∉ps i at no
    simpa [cost,side,city,OrdinaryExteriorThroughTriangle.price,add_comm] using best.2.2 no

private theorem side_cities (u v z : Nat) (nd : [u,v,z].Nodup) (j k : City) :
    (endpoints [side u v z j]).count (city u v z k)=(if k=j then 0 else 1) := by
  have adj (x y : Nat) : [(edge x y).1,(edge x y).2].Perm [x,y] := by
    rcases Nat.le_total x y with h|h
    · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
    · simpa only [edge,Nat.min_eq_right h,Nat.max_eq_left h] using List.Perm.swap x y []
  have cnt := (adj (city u v z (j+1)) (city u v z (j+2))).count_eq (city u v z k)
  change (endpoints [side u v z j]).count (city u v z k)=_ at cnt
  rw [cnt]
  have diff : u≠v ∧ u≠z ∧ v≠z := by simpa [and_assoc] using nd
  obtain ⟨a,b,c⟩ := diff
  fin_cases j <;> fin_cases k <;> simp [city,List.count_cons,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

private theorem distinct_side (u v z : Nat) (nd : [u,v,z].Nodup) : Function.Injective (side u v z) := by
  intro j k eq
  by_contra no
  have a := side_cities u v z nd j k; have b := side_cities u v z nd k k
  rw [eq] at a; simp [Ne.symm no] at a b; omega

private theorem bag (u v z : Nat) (nd : [u,v,z].Nodup) (w : Weights) (I : List Edge)
    (sup : ∀e∈I,∃j : City,e=side u v z j) :
    (∑j,I.count (side u v z j))=I.length ∧
    (∑j,(I.count (side u v z j):Int)*w (side u v z j).1 (side u v z j).2)=edgeWeight w I ∧
    ∀j,(endpoints I).count (city u v z j)+I.count (side u v z j)=I.length := by
  have inj := distinct_side u v z nd
  induction I with
  | nil => simp [endpoints,edgeWeight,total]
  | cons e I ih =>
    obtain ⟨k,rfl⟩ := sup e (.head _)
    obtain ⟨qty,value,deg⟩ := ih (fun q hq => sup q (.tail _ hq))
    have step (j : City) : (side u v z k::I).count (side u v z j)=I.count (side u v z j)+(if k=j then 1 else 0) := by
      simp only [List.count_cons,beq_iff_eq,inj.eq_iff]
    have counts : (∑j,(if k=j then 1 else 0 : Nat))=1 := by simp
    refine ⟨?_,?_,?_⟩
    · simp only [step,sum_add_distrib,counts,qty,List.length_cons]
    · simp only [step,Nat.cast_add,add_mul,sum_add_distrib,value]
      change _=w (side u v z k).1 (side u v z k).2+edgeWeight w I
      simp [add_comm]
    · intro j
      have ds := side_cities u v z nd k j
      have plus : endpoints (side u v z k::I)=endpoints [side u v z k]++endpoints I := rfl
      rw [plus,List.count_append,ds,step,List.length_cons]
      have eq := deg j
      by_cases h : k=j
      · rw [if_pos h.symm,if_pos h]; omega
      · rw [if_neg (Ne.symm h),if_neg h]; omega

private theorem req_size (u v z : Nat) (nd : [u,v,z].Nodup) (ps : Color → List Nat) (room : ∀i,(ps i).length≤2) :
    ∀i,(labelsReq u v z ps i).card≤2 := by
  have inj : Function.Injective (city u v z) := by
    intro j k h
    fin_cases j <;> fin_cases k <;> simp [city] at h ⊢ <;> simp_all
  intro i
  have sub : (labelsReq u v z ps i).image (city u v z)⊆(ps i).toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (mem_filter.mp hj).2
  rw [←card_image_of_injective _ inj]
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans (room i))

private theorem incidence (U : Finset (Fin n)) (B : Family n) (hu : U∈B) (v : Nat) (H : List Edge)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B H)) :
    (univ.filter (fun i => v∈pins U (ext i))).card+(endpoints (innerBag H U)).count v≤(endpoints H).count v := by
  let p := fun e => decide (crosses B e); let q := OrdinarySourceTightPacking.inside U
  have dis (e : Edge) (he : p e=true) : q e=false := decide_eq_false (outside U B hu e (of_decide_eq_true he))
  have order := (filters_union H p q dis).flatMap_right (fun e => [e.1,e.2])
  have all := ((List.filter_append_perm (fun e => p e || q e) H).flatMap_right (fun e => [e.1,e.2])).count_eq v
  rw [List.flatMap_append,List.count_append] at all
  have bound := (order.count_eq v).le.trans ((Nat.le_add_right _ _).trans all.le)
  simp only [List.flatMap_append,List.count_append] at bound
  change (endpoints (connecting B H)).count v+(endpoints (innerBag H U)).count v≤(endpoints H).count v at bound
  have out := (bill.flatMap_right (fun e => [e.1,e.2])).count_eq v
  change (endpoints ((List.finRange 5).flatMap ext)).count v=(endpoints (connecting B H)).count v at out
  let count (i : Color) := (endpoints (ext i)).count v
  have sum (xs : List Color) : (endpoints (xs.flatMap ext)).count v=(xs.map count).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa only [List.flatMap_cons,endpoints,List.flatMap_append,List.count_append,List.map_cons,List.sum_cons] using congrArg (count i+·) ih
  have charge := sum_bound (univ.filter (fun i => v∈pins U (ext i))) count (by
    intro i hi; exact List.count_pos_iff.mpr (List.mem_filter.mp (mem_filter.mp hi).2).1)
  rw [←sum,out] at charge
  omega

variable (h : 5≤n) (c : First n 2) (m : First n 1) (x : Third (relaxed h c m)) (w : Weights)
    (u v z : Fin n) (hr : [u,v,z]∈cyclesOf c) (B : Family n) (hu : [u,v,z].toFinset∈B)
    (ext : Palette) (bill : ((List.finRange 5).flatMap ext).Perm (connecting B (physicalBag h c m x w)))
    (slots : ∀i,(pins [u,v,z].toFinset (ext i)).length≤2) (tight : Tight (physicalBag h c m x w) [u,v,z].toFinset)
include hr hu bill slots tight

private theorem derive
    (condition : forced u.val v.val z.val (fun i => pins [u,v,z].toFinset (ext i)) (innerBag (physicalBag h c m x w) [u,v,z].toFinset) ∨
      ∀j : City,(endpoints (physicalBag h c m x w)).count (city u.val v.val z.val j)≤8) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  let r := [u,v,z]; let U := r.toFinset; let H := physicalBag h c m x w; let I := innerBag H U
  let ps := fun i => pins U (ext i); let a := fun j => I.count (side u.val v.val z.val j)
  let req := labelsReq u.val v.val z.val ps
  have simple := (List.nodup_flatten.mp (cyclesOf_unique c)).1 r hr
  have nd : [u.val,v.val,z.val].Nodup := simple.map Fin.val_injective
  have cardinal : U.card=3 := List.toFinset_card_of_nodup simple
  have ten : I.length=10 := by
    have bound := tight.2
    change I.length=5*(U.card-1) at bound
    omega
  have sides (e : Edge) (he : e∈I) : ∃j : City,e=side u.val v.val z.val j := by
    have hmem := List.mem_filter.mp he
    have ends : e.1∈labels U ∧ e.2∈labels U := of_decide_eq_true hmem.2
    have loc (v' : Nat) (hv : v'∈labels U) : v'∈[u.val,v.val,z.val] := by
      obtain ⟨i,hi,eq⟩ := mem_image.mp hv
      exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,eq⟩
    have edgeIn := on_rim e [u.val,v.val,z.val] rfl ((source_facts h c m x w).1 e hmem.1).1 (loc _ ends.1) (loc _ ends.2)
    change e∈[edge u.val v.val,edge v.val z.val,edge z.val u.val] at edgeIn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at edgeIn
    exact edgeIn.elim (fun h => ⟨2,h⟩) (fun h => h.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩))
  obtain ⟨mass,value,degree⟩ := bag u.val v.val z.val nd w I sides
  have cap (j : City) : a j≤5 := ((List.filter_sublist ..).subperm.count_le _).trans
    (pair_capacity h c m x w (side u.val v.val z.val j))
  have portCap (j : City) : (univ.filter (fun i => j∈req i)).card+(10-a j)≤(endpoints H).count (city u.val v.val z.val j) := by
    let v' := city u.val v.val z.val j
    have same : univ.filter (fun i => j∈req i)=univ.filter (fun i => v'∈pins U (ext i)) := by ext i; simp [req,labelsReq,v',ps]
    have charged := incidence U B hu v' H ext bill
    have d := degree j
    change (endpoints I).count v'+a j=I.length at d
    have count : 10-a j=(endpoints I).count v' := by omega
    rw [same,count]; exact charged
  have supply : Assigned req (fun j => 5-a j) := by
    rcases condition with pairs|eight
    · have upper (j : City) : (endpoints H).count (city u.val v.val z.val j)≤9 := by
        have atCity : ∃z' : Fin n,z'.val=city u.val v.val z.val j := by
          fin_cases j <;> first | exact ⟨u,rfl⟩ | exact ⟨v,rfl⟩ | exact ⟨z,rfl⟩
        obtain ⟨z',hz⟩ := atCity
        exact hz ▸ (source_facts h c m x w).2.2 z'
      exact (OrdinaryExteriorTriangleQuota.tight req a (mass.trans ten) cap (req_size _ _ _ nd ps slots)
        (fun j => (portCap j).trans (upper j))).mpr pairs
    · exact OrdinaryExteriorTriangleQuota.degree_eight req a (mass.trans ten) cap (req_size _ _ _ nd ps slots)
        (fun j => (portCap j).trans (eight j))
  have cover := labelled u.val v.val z.val ps a w cap supply
  apply OrdinaryExteriorThroughTriangle.canPay c r hr rfl H w ext slots
  exact value.symm.le.trans cover

/-- On a tight triangle of the physical source the three pair counts
suffice for any weights. Its city degrees already satisfy the bound nine. -/
theorem physical
    (pairs : forced u.val v.val z.val (fun i => pins [u,v,z].toFinset (ext i)) (innerBag (physicalBag h c m x w) [u,v,z].toFinset)) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset :=
  derive h c m x w u v z hr B hu ext bill slots tight (.inl pairs)

/-- If all three actual city degrees are at most eight, the source pays
for every palette with at most two pins per colour, for arbitrary prices. -/
theorem physical_eight (eight : ∀y∈[u,v,z],(endpoints (physicalBag h c m x w)).count y.val≤8) :
    OrdinaryChordThreeCutAlgorithm.CanPay (cyclesOf c) (physicalBag h c m x w) w ext [u,v,z].toFinset := by
  apply derive h c m x w u v z hr B hu ext bill slots tight
  apply Or.inr
  intro j
  have named : ∃y∈[u,v,z],y.val=city u.val v.val z.val j := by
    fin_cases j
    · exact ⟨u,by simp,rfl⟩
    · exact ⟨v,by simp,rfl⟩
    · exact ⟨z,by simp,rfl⟩
  obtain ⟨y,hy,eq⟩ := named
  exact eq ▸ eight y hy

end OrdinaryExteriorTriangleQuotaPrice
#print axioms OrdinaryExteriorTriangleQuotaPrice.labelled
#print axioms OrdinaryExteriorTriangleQuotaPrice.physical

#print axioms OrdinaryExteriorTriangleQuotaPrice.physical_eight
