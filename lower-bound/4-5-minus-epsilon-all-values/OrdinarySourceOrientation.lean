import OrdinarySourcePhysicalDensity
import OrdinaryHallAlgorithm

/-! Orient every indexed copy of the physical multigraph from an endpoint
city. The four slots at each city are distinct representatives for the
copies, treating parallel copies as different demands. -/
namespace OrdinarySourceOrientation
open OrdinaryColors OrdinaryCutDensity OrdinarySourceForestDensity Finset
open scoped BigOperators

abbrev Copy (es : List Edge) := Fin es.length
abbrev Slot (n : Nat) := Fin n × Fin 4

def sites (n : Nat) (e : Edge) : Finset (Fin n) := univ.filter (fun v => v.val=e.1 ∨ v.val=e.2)
def choices (n : Nat) (es : List Edge) (i : Copy es) : Finset (Slot n) := sites n (es.get i) ×ˢ univ

def citySlots (n : Nat) : List (Slot n) := (List.finRange n).product (List.finRange 4)
private theorem all_slots (n : Nat) (s : Slot n) : s ∈ citySlots n :=
  List.mem_product.mpr ⟨List.mem_finRange s.1,List.mem_finRange s.2⟩

/-- The assignment implementation uses the repository's zero/one cost
matching algorithm. Rows are indexed by positions in the edge bag. -/
def solver (n : Nat) (es : List Edge) := OrdinaryHallAlgorithm.run (List.finRange es.length) (citySlots n)
  List.mem_finRange (all_slots n) (choices n es)

def assign {n : Nat} (positive : 0<n) (es : List Edge) (i : Copy es) : Slot n :=
  ((solver n es).result i).getD (⟨0,positive⟩,0)

/-- Count a filtered list by its indices even when its entries repeat. -/
private theorem indexed_count {α : Type} (ls : List α) (p : α→Bool) :
    (univ.filter (fun i : Fin ls.length => p (ls.get i)=true)).card=(ls.filter p).length := by
  have all : (List.finRange ls.length).toFinset=univ := by ext i; simp [List.mem_finRange]
  have rows := List.filter_map (p:=p) ls.get (List.finRange ls.length)
  rw [List.finRange_map_get] at rows
  have size := congrArg List.length rows
  simp only [List.length_map] at size
  rw [←all,←List.toFinset_filter]
  rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  exact size.symm

private theorem hall {n : Nat} (es : List Edge) (fit : ∀e∈es,e.1<n ∧ e.2<n)
    (density : ∀ U : Finset (Fin n), inner (labels U) es≤4*U.card) :
    ∃ f : Copy es → Slot n, Function.Injective f ∧ ∀i, f i∈choices n es i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  let U := s.biUnion (fun i => sites n (es.get i))
  have contains (i : Copy es) (hi : i∈s) : (es.get i).1∈labels U ∧ (es.get i).2∈labels U := by
    have bound := fit (es.get i) (List.get_mem es i.val i.isLt)
    have left : (⟨(es.get i).1,bound.1⟩ : Fin n) ∈ U := mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩
    have right : (⟨(es.get i).2,bound.2⟩ : Fin n) ∈ U := mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩
    exact ⟨mem_image.mpr ⟨_,left,rfl⟩,mem_image.mpr ⟨_,right,rfl⟩⟩
  let p (e : Edge) := decide (e.1∈labels U ∧ e.2∈labels U)
  have sub : s ⊆ univ.filter (fun i : Copy es => p (es.get i)=true) := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,decide_eq_true (contains i hi)⟩
  have bound := (card_le_card sub).trans_eq (indexed_count es p)
  change s.card ≤ inner (labels U) es at bound
  have same : s.biUnion (choices n es)=U ×ˢ (univ : Finset (Fin 4)) := by
    ext z
    simp only [choices,U,mem_biUnion,mem_product,mem_univ,and_true]
  rw [same,card_product,card_univ,Fintype.card_fin]
  exact bound.trans ((density U).trans_eq (Nat.mul_comm ..))

/-- The reported orientation is bijective onto the four slots at each
city, and the chosen tail is one of the endpoints of that very copy. -/
theorem orient {n : Nat} (positive : 0<n) (es : List Edge) (fit : ∀e∈es,e.1<n ∧ e.2<n)
    (density : ∀U : Finset (Fin n),inner (labels U) es≤4*U.card) (mass : es.length=4*n) :
    Function.Bijective (assign positive es) ∧
      ∀i : Copy es, (solver n es).result i=some (assign positive es i) ∧
        ((assign positive es i).1.val=(es.get i).1 ∨ (assign positive es i).1.val=(es.get i).2) := by
  let cs := List.finRange es.length
  let rs := citySlots n
  obtain ⟨all,inject⟩ := OrdinaryHallAlgorithm.correct cs rs (List.nodup_finRange _) ((List.nodup_finRange _).product (List.nodup_finRange _))
    List.mem_finRange (all_slots n) (choices n es) (hall es fit density)
  have used (i : Copy es) : (solver n es).result i=some (assign positive es i) ∧ assign positive es i∈choices n es i := by
    obtain ⟨r,per,selected⟩ := all i
    change (solver n es).result i=some r at selected
    simp only [assign,selected,Option.getD_some]; exact ⟨trivial,per⟩
  constructor
  · apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b eq; exact inject a b _ ((used a).1.trans (congrArg some eq)) (used b).1
    · simp [Slot,Copy,mass,Nat.mul_comm]
  · intro i; exact ⟨(used i).1,(mem_filter.mp (mem_product.mp (used i).2).1).2⟩

def tailCity {n : Nat} {es : List Edge} (f : Copy es→Slot n) (i : Copy es) := (f i).1.val
def headCity {n : Nat} {es : List Edge} (f : Copy es→Slot n) (i : Copy es) :=
  if tailCity f i=(es.get i).1 then (es.get i).2 else (es.get i).1

def outdegree {n : Nat} {es : List Edge} (f : Copy es→Slot n) (v : Fin n) := (univ.filter (fun i => (f i).1=v)).card
def indegree {n : Nat} {es : List Edge} (f : Copy es→Slot n) (v : Fin n) := (univ.filter (fun i => headCity f i=v.val)).card

private theorem four_out {n : Nat} {es : List Edge} (f : Copy es→Slot n) (bij : Function.Bijective f) (v : Fin n) : outdegree f v=4 := by
  let T : Finset (Copy es) := univ.filter (fun i => (f i).1=v)
  have image : T.image f=({v} : Finset (Fin n)) ×ˢ (univ : Finset (Fin 4)) := by
    ext s; constructor
    · rintro hs; obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hi).2,mem_univ _⟩
    · intro hs; obtain ⟨i,rfl⟩ := bij.2 s
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (mem_product.mp hs).1⟩,rfl⟩
  change T.card=4
  rw [←card_image_of_injective T bij.1,image]; simp

/-- A saturated four-slot assignment must leave every strictly sparse
set of cities along at least one oriented copy. -/
theorem outgoing_cut {n : Nat} (es : List Edge) (f : Copy es → Slot n) (bij : Function.Bijective f)
    (hit : ∀ i, tailCity f i=(es.get i).1 ∨ tailCity f i=(es.get i).2)
    (U : Finset (Fin n)) (slack : inner (labels U) es<4*U.card) :
    ∃ i : Copy es, (f i).1∈U ∧ headCity f i∉labels U := by
  let T : Finset (Copy es) := univ.filter (fun i => (f i).1∈U)
  have image : T.image f=U ×ˢ (univ : Finset (Fin 4)) := by
    ext s; constructor
    · intro hs; obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact mem_product.mpr ⟨(mem_filter.mp hi).2,mem_univ _⟩
    · intro hs; obtain ⟨i,rfl⟩ := bij.2 s
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_product.mp hs).1⟩,rfl⟩
  have size : T.card=4*U.card := by
    rw [←card_image_of_injective T bij.1,image]; simp [Nat.mul_comm]
  by_contra no
  let p (e : Edge) := decide (e.1∈labels U ∧ e.2∈labels U)
  have inside : T ⊆ univ.filter (fun i : Copy es => p (es.get i)=true) := by
    intro i hi
    have hu : (f i).1∈U := (mem_filter.mp hi).2
    have left : tailCity f i∈labels U := mem_image.mpr ⟨(f i).1,hu,rfl⟩
    have right : headCity f i∈labels U := by
      by_contra neg
      exact no ⟨i,hu,neg⟩
    apply mem_filter.mpr; refine ⟨mem_univ _,decide_eq_true ?_⟩
    by_cases first : tailCity f i=(es.get i).1
    · rw [headCity,if_pos first] at right
      exact ⟨first ▸ left,right⟩
    · rw [headCity,if_neg first] at right
      exact ⟨right,(Or.resolve_left (hit i) first) ▸ left⟩
  have bound := (card_le_card inside).trans_eq (indexed_count es p)
  change T.card ≤ inner (labels U) es at bound; omega

private theorem incidents (es : List Edge) (strict : ∀ e∈es,e.1<e.2) (v : Nat) :
    (es.filter (fun e => decide (e.1=v ∨ e.2=v))).length=(endpoints es).count v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have lt := strict e (by simp)
    have eq := ih (fun q hq => strict q (by simp [hq]))
    by_cases a : e.1=v <;> by_cases b : e.2=v <;> simp [endpoints,List.filter_cons,a,b,List.count_cons,beq_iff_eq] at eq ⊢ <;> omega

/-- Each incoming plus outgoing count equals the original multiplicity of
that city among all endpoints, including those of parallel copies. -/
theorem degrees {n : Nat} (es : List Edge) (strict : ∀ e∈es,e.1<e.2) (f : Copy es→Slot n)
    (bij : Function.Bijective f) (hit : ∀i,tailCity f i=(es.get i).1 ∨ tailCity f i=(es.get i).2)
    (v : Fin n) : outdegree f v=4 ∧ indegree f v+outdegree f v=(endpoints es).count v.val := by
  let incoming : Finset (Copy es) := univ.filter (fun i => headCity f i=v.val)
  let outgoing : Finset (Copy es) := univ.filter (fun i => (f i).1=v)
  have membership (i : Copy es) :
      ((es.get i).1=v.val ∨ (es.get i).2=v.val) ↔ headCity f i=v.val ∨ (f i).1=v := by
    have choice := hit i
    have lt := strict (es.get i) (List.get_mem es i.val i.isLt)
    change (tailCity f i)=_ ∨ (tailCity f i)=_ at choice
    rw [←Fin.val_inj]; change _ ↔headCity f i=v.val ∨ tailCity f i=v.val
    unfold headCity
    rcases choice with left|right
    · simp [left,or_comm]
    · have diff : tailCity f i≠(es.get i).1 := by omega
      rw [if_neg diff,right]
  have dis : Disjoint incoming outgoing := by
    apply Finset.disjoint_left.mpr; intro i a b
    have hi := (mem_filter.mp a).2
    have lo := congrArg Fin.val (mem_filter.mp b).2
    change tailCity f i=v.val at lo
    have lt := strict (es.get i) (List.get_mem es i.val i.isLt)
    change headCity f i=v.val at hi
    unfold headCity at hi; split at hi <;> rcases hit i with h|h <;> omega
  let p (e : Edge) := decide (e.1=v.val ∨ e.2=v.val)
  have whole : incoming∪outgoing = univ.filter (fun i => p (es.get i)=true) := by
    ext i; simp only [incoming,outgoing,p,mem_union,mem_filter,mem_univ,true_and,decide_eq_true_eq,membership]
  refine ⟨four_out f bij v,?_⟩
  change incoming.card+outgoing.card=(endpoints es).count v.val
  rw [←card_union_of_disjoint dis,whole,indexed_count]; exact incidents es strict v.val

/-- The measured number of assignment-table inspections; the explicit
bipartite sides have one row per copy and four columns per city. -/
theorem work (n : Nat) (es : List Edge) : (solver n es).inspections ≤
    CenterAlgorithm.factorBudget ((es.length+4*n)*2) 1 1 := by
  have size : (citySlots n).length=4*n := (List.length_product (List.finRange n) (List.finRange 4)).trans (by simp only [List.length_finRange]; omega)
  have cost := OrdinaryHallAlgorithm.work (List.finRange es.length) (citySlots n) List.mem_finRange (all_slots n) (choices n es)
  rw [List.length_finRange,size] at cost; exact cost


open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover OrdinaryFiveSimpleSource TourAlgorithm

def physicalBag {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :=
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  C++C++M++M++heavyBag (relaxed h c m) (chosen x) C M w

private theorem actual_vertices {n : Nat} (es : List Edge) (fit : ∀e∈es,e.1<n ∧ e.2<n) :
    (∑v : Fin n,(endpoints es).count v.val)=2*es.length := by
  let towns := labels (univ : Finset (Fin n))
  have here (v : Nat) (hv : v<n) : v∈towns := mem_image.mpr ⟨(⟨v,hv⟩ : Fin n),mem_univ _,rfl⟩
  have both (e : Edge) (he : e∈es) := And.intro (here _ (fit e he).1) (here _ (fit e he).2)
  have zero : boundary towns es=0 := by
    apply List.length_eq_zero.mpr; apply List.filter_eq_nil_iff.mpr
    intro e he; simp [(both e he).1,(both e he).2]
  have inside : inner towns es=es.length := by
    unfold inner; rw [List.filter_eq_self.mpr (fun e he => decide_eq_true (both e he))]
  have hand := handshake_fin (univ : Finset (Fin n)) es
  change _=2*inner towns es+boundary towns es at hand
  simpa [inside,zero] using hand

/-- Source shape, total copy count, and physical degree cap are derived
from the selected factors. Every numbered occurrence counts separately. -/
theorem source_facts {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    (∀e∈H,e.1<e.2 ∧ e.2<n) ∧ H.length=4*n ∧ ∀v : Fin n,(endpoints H).count v.val≤9 := by
  let C := edgeList (chosen c)
  let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w
  have initial {k : Nat} (f : First n k) (e : Edge) (he : e∈edgeList (chosen f)) : e.1<e.2 ∧ e.2<n := by
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp he
    exact ⟨y.property,y.val.2.isLt⟩
  have valid (e : Edge) (he : e∈H) : e.1<e.2 ∧ e.2<n := by
    simp only [H,physicalBag,List.mem_append] at he
    rcases he with (((a|a)|a)|a)|a
    · exact initial c _ a
    · exact initial c _ a
    · exact initial m _ a
    · exact initial m _ a
    · exact heavy_shape _ _ _ _ _ _ a
  have deg (v : Fin n) : (endpoints H).count v.val=6+(endpoints R).count v.val := by
    have bound {k : Nat} (f : First n k) : (endpoints (edgeList (chosen f))).count v.val=k := by
      rw [selected_degree _ (projection f),List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr v.isLt),Nat.mul_one]
    change (endpoints (C++C++M++M++R)).count _=_
    have app (a b : List Edge) : (endpoints (a++b)).count v.val=(endpoints a).count v.val+(endpoints b).count v.val := by simp [endpoints]
    rw [app,app,app,app]; change _=_; rw [show (endpoints C).count v.val=2 from bound c,show (endpoints M).count v.val=1 from bound m]
  have total := (OrdinarySourceCutBalance.physical h c m x w univ).2
  change (∑v : Fin n,(endpoints R).count v.val)=2*n at total
  have card := actual_vertices H (fun e he => ⟨(valid e he).1.trans (valid e he).2,(valid e he).2⟩)
  simp only [deg,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total] at card
  have mass : H.length=4*n := by
    norm_num at card; omega
  refine ⟨valid,mass,?_⟩
  intro v
  have Rbound : (endpoints R).count v.val≤3 := by
    unfold R heavyBag OrdinaryColors.heavier
    dsimp only; split
    · exact OrdinaryBalancedCityDegree.rounded_degree _ _ (projection x) C M [] true v
    · exact OrdinaryBalancedCityDegree.rounded_degree _ _ (projection x) C M [] false v
  change (endpoints H).count v.val≤9; rw [deg]; omega

/-- The selected source factors yield a computed orientation of each of
the 4n copies, with exactly four exits and at most five entries per city. -/
theorem physical {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights) :
    let H := physicalBag h c m x w
    let f := assign (n:=n) (by omega) H
    Function.Bijective f ∧
      (∀i : Copy H, (solver n H).result i=some (f i) ∧
        (tailCity f i=(H.get i).1 ∨ tailCity f i=(H.get i).2)) ∧
      ∀v : Fin n,outdegree f v=4 ∧ indegree f v≤5 := by
  let H := physicalBag h c m x w
  let f := assign (n:=n) (by omega) H
  obtain ⟨shape,mass,cap⟩ := source_facts h c m x w
  have density (U : Finset (Fin n)) : inner (labels U) H≤4*U.card := by
    have budget := OrdinarySourcePhysicalDensity.boundary_budget h c m x w U
    change 2*inner (labels U) H+_+_+_≤8*U.card at budget
    omega
  obtain ⟨bij,hit⟩ := orient (n:=n) (by omega) H
    (fun e he => ⟨(shape e he).1.trans (shape e he).2,(shape e he).2⟩) density mass
  refine ⟨bij,hit,?_⟩
  intro v
  obtain ⟨out,inc⟩ := degrees H (fun e he => (shape e he).1) f bij (fun i => (hit i).2) v
  have bound : (endpoints H).count v.val≤9 := cap v
  change outdegree f v=4 ∧ indegree f v≤5
  exact ⟨out,by omega⟩

/-- At every cut crossed by the undirected source there is a directed
exit under this same computed orientation. Applying the theorem also to
the complementary set gives a crossing in the opposite direction. -/
theorem physical_exit {n : Nat} (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (U : Finset (Fin n)) :
    let H := physicalBag h c m x w
    let f := assign (n:=n) (by omega) H
    0<boundary (labels U) H → ∃i : Copy H,(f i).1∈U ∧ headCity f i∉labels U := by
  let C := edgeList (chosen c)
  let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let H := physicalBag h c m x w
  let S := labels U
  let f := assign (n:=n) (by omega) H
  change 0<boundary S H → ∃i : Copy H,(f i).1∈U ∧ headCity f i∉labels U
  intro crossed
  have app (a b : List Edge) : boundary S (a++b)=boundary S a+boundary S b := by
    simp [boundary,List.filter_append]
  change 0<boundary S (C++C++M++M++R) at crossed
  rw [app,app,app,app] at crossed
  have budget := OrdinarySourcePhysicalDensity.boundary_budget h c m x w U
  change 2*inner S H+boundary S C+2*boundary S M+boundary S R≤8*U.card at budget
  obtain ⟨bij,hit,_⟩ := physical h c m x w
  apply outgoing_cut H f bij (fun i => (hit i).2) U
  change inner S H<4*U.card
  omega

end OrdinarySourceOrientation
#print axioms OrdinarySourceOrientation.orient
#print axioms OrdinarySourceOrientation.work
#print axioms OrdinarySourceOrientation.degrees
#print axioms OrdinarySourceOrientation.outgoing_cut
#print axioms OrdinarySourceOrientation.source_facts
#print axioms OrdinarySourceOrientation.physical
#print axioms OrdinarySourceOrientation.physical_exit
