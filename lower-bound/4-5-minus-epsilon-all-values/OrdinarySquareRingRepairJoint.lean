import OrdinarySquareRingRepair
import OrdinaryPhysicalSquareAssembly
import OrdinaryOpenSquareRings
import OrdinarySquareRingRepairSecond
import OrdinarySquareRingRepairTiles

/-! Combine the repaired ring with the second graph on the same cities.
The first graph may also have an independently colored part outside the
ring. The second graph can use links between the two parts. -/
namespace OrdinarySquareRingRepairJoint
open OrdinaryColors OrdinaryPhysicalSquareAssembly OrdinarySquareRingTransitions
open OrdinarySquareRingRepair OrdinaryPhysicalSquareRing OrdinaryTwoColors
open OrdinarySquareRingRepairTiles (Input mark side01 Decision action complementary selected)
open PathSplice TourAlgorithm
attribute [local instance 2000] instBEqOfDecidableEq

def three (f : Color → Forest) := classEdges (f 0) ++ classEdges (f 1) ++ classEdges (f 2)

theorem combine (f o : Color → Forest) (q : Forest × Forest)
    (rs os vs : List Nat) (span : (rs++os).Perm vs)
    (left : ∀ c,(cities (f c)).Perm rs) (out : ∀ c,(cities (o c)).Perm os)
    (right : (cities q.1).Perm vs ∧ (cities q.2).Perm vs)
    (stock : List Edge) (conserve : (three f ++ (classEdges q.1 ++ classEdges q.2)).Perm stock) :
    ∃ cs : List Forest, cs.length=5 ∧ (∀ t∈cs,(cities t).Perm vs) ∧
      (cs.flatMap classEdges).Perm (stock ++ three o) := by
  let g := fun c => f c ++ o c
  have spans (c) : (cities (g c)).Perm vs := by
    simpa only [g,cities,List.flatMap_append] using ((left c).append (out c)).trans span
  refine ⟨[g 0,g 1,g 2,q.1,q.2],rfl,?_,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    exacts [spans 0,spans 1,spans 2,right.1,right.2]
  · have combined := Multiset.coe_eq_coe.mpr conserve
    apply Multiset.coe_eq_coe.mp
    simp only [g,three,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      classEdges,List.flatMap_append,←Multiset.coe_add] at combined ⊢
    rw [←combined]
    ac_rfl

private theorem join_five (p : List (Tile × Bool)) (f o : Color → Forest)
    (os vs : List Nat) (span : (p.flatMap (fun x => nodes x.1) ++ os).Perm vs) (nd : vs.Nodup)
    (left : ∀ c,(cities (f c)).Perm (p.flatMap (fun x => nodes x.1)))
    (out : ∀ c,(cities (o c)).Perm os) (old : List Edge)
    (same : (three f ++ p.map (fun x => OrdinarySquareRingRepairSecond.selectedSide x.1 x.2)).Perm old)
    (m : List Edge) (sorted : ∀ e∈m,e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cc : List Component) (parts : (cc.flatMap Component.vertices).Perm vs)
    (ready : ∀ x∈p, OrdinarySquareRingRepairSecond.permits (m ++ cc.flatMap Component.edges) x.1 false=true) :
    ∃ cs : List Forest, cs.length=5 ∧ (∀ t∈cs,(cities t).Perm vs) ∧
      (cs.flatMap classEdges).Perm (old ++ (m ++ cc.flatMap Component.edges) ++ three o) := by
  have unique := (List.nodup_append.mp (span.nodup_iff.mpr nd)).1
  obtain ⟨red,blue,edges⟩ := OrdinarySquareRingRepairSecond.forests_spec p vs nd m sorted perfect cc parts unique
    (fun _ h => span.mem_iff.mp (List.mem_append_left _ h))
    (OrdinarySquareRingRepairSecond.permits_plan vs nd m perfect cc parts p ready)
  apply combine f o _ _ os vs span left out ⟨red,blue⟩
  exact (List.Perm.append_left _ edges).trans (by simpa only [List.append_assoc] using same.append_right (m ++ cc.flatMap Component.edges))

theorem tour_of_five (cs : List Forest) (vs : List Nat) (bag : List Edge)
    (count : cs.length=5) (span : ∀ t∈cs,(cities t).Perm vs)
    (es : (cs.flatMap classEdges).Perm bag)
    (w : Weights) (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j)
    (H : Int) (price : 4*H≤edgeWeight w bag) :
    (finish w vs cs).Perm vs ∧ 4*H≤5*cycleCost w (finish w vs cs) := by
  have bound := all_charge w sym nn vs cs
  rw [count,show edgeWeight w _ = _ from total_perm _ es] at bound
  exact ⟨finish_tour w vs cs span,price.trans bound⟩

/-- Original combined bag, independent of which squares are changed. -/
def stock (bs : List Tile) (o : Color → Forest) (m : List Edge) (cc : List Component) :=
  (bs.flatMap internal ++ ringLinks bs ++ bs.map side01) ++ (m ++ cc.flatMap Component.edges) ++ three o

/-- Use the very same minimum repair in both exchange graphs. The physical
readiness test uses only the unchanged graph and side 01. The other side
is feasible under precisely the same test. -/
theorem five (is : List Input) (ok : ∀ i∈is,admissible i.1.row)
    (enough : 2 ≤ initial (is.map mark) + available (is.map mark))
    (o : Color → Forest) (os vs : List Nat) (out : ∀ c,(cities (o c)).Perm os)
    (span : ((is.map Prod.fst).flatMap nodes ++ os).Perm vs) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m,e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cc : List Component) (parts : (cc.flatMap Component.vertices).Perm vs)
    (ready : ∀ i∈is, OrdinarySquareRingRepairSecond.permits (m ++ cc.flatMap Component.edges) i.1 false=true) :
    ∃ cs : List Forest, cs.length=5 ∧ (∀ t∈cs,(cities t).Perm vs) ∧
      (cs.flatMap classEdges).Perm (stock (is.map Prod.fst) o m cc) := by
  let ds := selected is
  let p := ds.map action
  obtain ⟨original,_,_,_,⟨f,accounts⟩,_⟩ := OrdinarySquareRingRepairTiles.minimum_tiles is
    (List.nodup_append.mp (span.nodup_iff.mpr nd)).1 ok enough
  change ds.map Decision.input=is at original
  have nodeList : p.flatMap (fun x => nodes x.1) = (is.map Prod.fst).flatMap nodes := by
    rw [←original]
    simp only [p,List.flatMap_map,List.map_map,Function.comp_def,action]
  have pay : p.map (fun x => OrdinarySquareRingRepairSecond.selectedSide x.1 x.2)=ds.map complementary := by
    rw [show p=ds.map action from rfl,List.map_map]
    rfl
  apply join_five p f o os vs (nodeList ▸ span) nd (fun c => nodeList ▸ (accounts.1 c).1) out
    ((is.map Prod.fst).flatMap internal ++ ringLinks (is.map Prod.fst) ++ (is.map Prod.fst).map side01)
    (by rw [pay]; exact accounts.2.2) m sorted perfect cc parts
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact ready d.input (original ▸ List.mem_map.mpr ⟨d,hd,rfl⟩)

/-- Take the best completion of the five classes. The price hypothesis
uses the original bag, before choosing the minimum repair. -/
theorem four_fifths (is : List Input) (ok : ∀ i∈is,admissible i.1.row)
    (enough : 2 ≤ initial (is.map mark) + available (is.map mark))
    (o : Color → Forest) (os vs : List Nat) (out : ∀ c,(cities (o c)).Perm os)
    (span : ((is.map Prod.fst).flatMap nodes ++ os).Perm vs) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m,e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cc : List Component) (parts : (cc.flatMap Component.vertices).Perm vs)
    (ready : ∀ i∈is, OrdinarySquareRingRepairSecond.permits (m ++ cc.flatMap Component.edges) i.1 false=true)
    (w : Weights) (sym : ∀ i j,w i j=w j i) (nn : ∀ i j,0≤w i j)
    (H : Int) (price : 4*H ≤ edgeWeight w (stock (is.map Prod.fst) o m cc)) :
    ∃ cs : List Forest, cs.length=5 ∧ (cs.flatMap classEdges).Perm (stock (is.map Prod.fst) o m cc) ∧
      (finish w vs cs).Perm vs ∧ 4*H ≤ 5*cycleCost w (finish w vs cs) := by
  obtain ⟨cs,length,covers,bag⟩ := five is ok enough o os vs out span nd m sorted perfect cc parts ready
  exact ⟨cs,length,bag,tour_of_five cs vs _ length covers bag w sym nn H price⟩

end OrdinarySquareRingRepairJoint
#print axioms OrdinarySquareRingRepairJoint.tour_of_five
#print axioms OrdinarySquareRingRepairJoint.five
#print axioms OrdinarySquareRingRepairJoint.four_fifths
