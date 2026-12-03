import OrdinaryOpenSquareRings
import OrdinaryPhysicalSquareAssembly
import OrdinaryInitialOptimization

/-! The second graph after changing a deleted perimeter side. Each square
contributes either 01 or 23. We can attach the selected side to either
endpoint of a detached two-vertex set crossing from 01 to 23. The four
choices are tested against the reduced graph, before any side is inserted. -/
namespace OrdinarySquareRingRepairSecond
open OrdinaryPhysicalSquareAssembly (Tile nodes)
open OrdinaryOpenSquareRings
open OrdinarySquareRing (Square towns)
open OrdinaryExchangeLocalSwitch (degree)
open OrdinaryTwoColors (Component)
open OrdinaryColors PathSplice

abbrev Orientation := Bool × Bool

private def pick (start : Nat) (b : Bool) := if b then start+1 else start

/-- Which side of the original physical tile is returned to the second graph. -/
def selectedSide (b : Tile) (flip : Bool) : Edge :=
  if flip then edge (b.site 2) (b.site 3) else edge (b.site 0) (b.site 1)

private def locations (flip : Bool) (x : Orientation) : Square :=
  let l := pick 0 x.1
  let l' := pick 0 (!x.1)
  let r := pick 2 x.2
  let r' := pick 2 (!x.2)
  if flip then ⟨r',l',l,r⟩ else ⟨l',r',r,l⟩

private def frame (b : Tile) (flip : Bool) (x : Orientation) : Square :=
  let s := locations flip x
  ⟨b.site s.a,b.site s.b,b.site s.c,b.site s.d⟩

private instance decReady (base : List Edge) (s : Square) : Decidable (Ready base s) := by
  unfold Ready; infer_instance

private def choices : List Orientation := [(false,false),(false,true),(true,false),(true,true)]
private theorem included (x : Orientation) : x ∈ choices := by
  obtain ⟨i,j⟩ := x; cases i <;> cases j <;> decide

private def choose (base : List Edge) (b : Tile) (flip : Bool) : Option Orientation :=
  choices.find? (fun x => decide (Ready base (frame b flip x)))

/-- The selected side admits at least one of the four physical orientations. -/
def permits (base : List Edge) (b : Tile) (flip : Bool) : Bool := (choose base b flip).isSome

private theorem permits_iff (base : List Edge) (b : Tile) (flip : Bool) :
    permits base b flip = true ↔ ∃ x, Ready base (frame b flip x) := by
  change (choices.find? _).isSome = true ↔ _
  rw [List.find?_isSome]
  simp only [decide_eq_true_eq,included,true_and]

private def chosen (base : List Edge) (b : Tile) (flip : Bool) : Square :=
  frame b flip ((choose base b flip).getD (false,false))

private theorem chosen_ready (base : List Edge) (b : Tile) (flip : Bool) (h : permits base b flip=true) :
    Ready base (chosen base b flip) := by
  cases eq : choose base b flip with
  | none => simp [permits,eq] at h
  | some x =>
    have pass := List.find?_some (p:=fun x => decide (Ready base (frame b flip x))) eq
    simpa [chosen,eq] using of_decide_eq_true pass

private theorem geometry (b : Tile) (flip : Bool) (x : Orientation) :
    (towns (frame b flip x)).Perm (nodes b) ∧ side (frame b flip x) = selectedSide b flip := by
  have pm : ∀ f : Bool, ∀ o : Orientation, (towns (locations f o)).Perm [0,1,2,3] := by
    rintro f ⟨i,j⟩; cases f <;> cases i <;> cases j <;> decide
  refine ⟨(pm flip x).map b.site,?_⟩
  have comm (a c : Nat) : edge a c = edge c a := by simp [edge,Nat.min_comm,Nat.max_comm]
  obtain ⟨i,j⟩ := x
  cases flip <;> cases i <;> cases j <;> first | rfl | exact comm _ _

def forests (plan : List (Tile × Bool)) (m : List Edge) (cs : List Component) : Forest × Forest :=
  right (plan.map (fun x => chosen (m ++ cs.flatMap Component.edges) x.1 x.2)) m cs

theorem forests_spec (plan : List (Tile × Bool)) (vs : List Nat) (nd : vs.Nodup)
    (m : List Edge) (sorted : ∀ e∈m,e.1≤e.2) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs)
    (rows : (plan.flatMap (fun x => nodes x.1)).Nodup)
    (present : plan.flatMap (fun x => nodes x.1) ⊆ vs)
    (ready : ∀ x∈plan, permits (m ++ cs.flatMap Component.edges) x.1 x.2 = true) :
    let p := forests plan m cs
    (cities p.1).Perm vs ∧ (cities p.2).Perm vs ∧
      (classEdges p.1 ++ classEdges p.2).Perm
        (plan.map (fun x => selectedSide x.1 x.2) ++ (m ++ cs.flatMap Component.edges)) := by
  let base := m ++ cs.flatMap Component.edges
  let get (x : Tile × Bool) := chosen base x.1 x.2
  have one (x : Tile × Bool) : (towns (get x)).Perm (nodes x.1) ∧ side (get x) = selectedSide x.1 x.2 :=
    geometry x.1 x.2 _
  have covered : ((plan.map get).flatMap towns).Perm (plan.flatMap (fun x => nodes x.1)) := by
    induction plan with
    | nil => exact .refl _
    | cons h t ih =>
      simp only [List.map_cons,List.flatMap_cons]
      apply (one h).1.append
      exact ih (List.nodup_append.mp rows).2.1 (fun _ hx => present (List.mem_append_right _ hx))
        (fun x hx => ready x (by simp [hx]))
  have cert := right_spec (plan.map get) vs nd m sorted perfect cs parts
    (covered.nodup_iff.mpr rows) (fun _ h => present (covered.mem_iff.mp h)) (by
      intro s hs; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs; exact chosen_ready _ _ _ (ready x hx))
  have keys : (plan.map get).map side=plan.map (fun x => selectedSide x.1 x.2) := by
    rw [List.map_map]; exact List.map_congr_left (fun x _ => (one x).2)
  rw [keys] at cert; exact cert

/-- The same detached cross pair certifies either side under the degree
cap. If the kept side passes the test, this graph cannot veto a flip. -/
theorem permits_eq (base : List Edge) (b : Tile) (cap : ∀ v,degree v base ≤ 3) :
    permits base b false = permits base b true := by
  have move (x : Orientation) : Ready base (frame b false x) ↔ Ready base (frame b true x) := by
    constructor <;> intro old <;> refine ⟨cap _,fun e he => ?_⟩ <;>
      simpa only [frame,locations,Bool.false_eq_true,if_false,if_true,or_comm] using old.2 e he
  have conv : permits base b false=true ↔ permits base b true=true := by
    rw [permits_iff,permits_iff]; exact exists_congr move
  cases h : permits base b false <;> cases g : permits base b true <;> simp_all

/-- In physical coordinates the test asks for a closed pair containing
one corner of 01 and one corner of 23. Multiplicities are allowed. -/
theorem permits_iff_cross (base : List Edge) (b : Tile) (flip : Bool) (cap : ∀ v,degree v base ≤ 3) :
    permits base b flip = true ↔
      ∃ (i j : Bool), ∀ e∈base,
        (e.1 = b.site (if i then 1 else 0) ∨ e.1 = b.site (if j then 3 else 2)) ↔
        (e.2 = b.site (if i then 1 else 0) ∨ e.2 = b.site (if j then 3 else 2)) := by
  rw [permits_iff]
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    refine ⟨i,j,fun e he => ?_⟩
    cases flip <;> simpa only [frame,locations,pick,Bool.false_eq_true,if_false,if_true,or_comm] using h.2 e he
  · rintro ⟨i,j,h⟩
    refine ⟨(i,j),cap _,fun e he => ?_⟩
    cases flip <;> simpa only [frame,locations,pick,Bool.false_eq_true,if_false,if_true,or_comm] using h e he

private theorem close_walk (a z : Nat) (xs : List Nat) (endCity : Nat) :
    walkEdges a (xs++[z]) endCity = walkEdges a xs z ++ [edge z endCity] := by
  induction xs generalizing a with
  | nil => rfl
  | cons h xs ih => exact congrArg (edge a h :: ·) (ih h)

private theorem component_cap (v : Nat) (c : Component) : degree v c.edges ≤ 2*c.vertices.count v := by
  have bound := OrdinaryInitialOptimization.cover_incidence [c.vertices] v
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil] at bound
  cases c with
  | path p =>
    cases p with
    | single z => simp [degree,Component.edges,pathEdges,endpoints]
    | chain a xs z =>
      change (endpoints (walkEdges a (xs++[z]) a)).count v = _ at bound
      rw [close_walk] at bound
      simp only [endpoints,List.flatMap_append,List.count_append] at bound
      change ((walkEdges a xs z).flatMap (fun e => [e.1,e.2])).count v ≤ _
      omega
  | ring a b xs z =>
    change (endpoints (edge a b :: walkEdges b (xs++[z]) a)).count v = _ at bound
    rw [close_walk] at bound
    exact bound.le

private theorem comp_total (v : Nat) (cs : List Component) :
    degree v (cs.flatMap Component.edges) ≤ 2*(cs.flatMap Component.vertices).count v := by
  induction cs with
  | nil => simp [degree,endpoints]
  | cons c cs ih =>
    have bound := component_cap v c
    simp only [List.flatMap_cons,degree,endpoints,List.flatMap_append,List.count_append] at bound ih ⊢
    omega

/-- A spanning perfect matching and the components in the reduced graph
supply the cap themselves, including cities elsewhere in the graph. -/
theorem permits_eq_on_base (vs : List Nat) (nd : vs.Nodup) (m : List Edge) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs) (b : Tile) :
    permits (m ++ cs.flatMap Component.edges) b false = permits (m ++ cs.flatMap Component.edges) b true := by
  apply permits_eq
  intro v
  have cp := comp_total v cs
  rw [parts.count_eq v] at cp
  have one := List.nodup_iff_count_le_one.mp nd v
  have get := perfect.count_eq v
  change (endpoints (m ++ cs.flatMap Component.edges)).count v ≤ 3
  rw [show endpoints (m ++ cs.flatMap Component.edges) = endpoints m ++ endpoints (cs.flatMap Component.edges) from List.flatMap_append ..,
    List.count_append,get]
  unfold degree at cp; omega

/-- Readiness need only be checked for the original side of each tile.
The first graph can subsequently choose the flips independently. -/
theorem permits_plan (vs : List Nat) (nd : vs.Nodup) (m : List Edge) (perfect : (endpoints m).Perm vs)
    (cs : List Component) (parts : (cs.flatMap Component.vertices).Perm vs)
    (plan : List (Tile × Bool))
    (kept : ∀ x∈plan, permits (m ++ cs.flatMap Component.edges) x.1 false = true) :
    ∀ x∈plan, permits (m ++ cs.flatMap Component.edges) x.1 x.2 = true := by
  rintro ⟨b, flip⟩ h
  cases flip with
  | false => exact kept _ h
  | true => exact (permits_eq_on_base vs nd m perfect cs parts b).symm.trans (kept _ h)

end OrdinarySquareRingRepairSecond
#print axioms OrdinarySquareRingRepairSecond.forests_spec
#print axioms OrdinarySquareRingRepairSecond.permits_eq
#print axioms OrdinarySquareRingRepairSecond.permits_iff_cross
#print axioms OrdinarySquareRingRepairSecond.permits_eq_on_base
#print axioms OrdinarySquareRingRepairSecond.permits_plan
