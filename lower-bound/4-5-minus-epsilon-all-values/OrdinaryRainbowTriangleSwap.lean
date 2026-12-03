import OrdinaryEulerianSwap
import OrdinaryRainbowComponents
import OrdinaryRainbowNetworkInput
import Mathlib.Data.List.Perm.Subperm

/-! Extract a simultaneous matching/cover exchange from a nonempty Eulerian
set of matching links between triangle rows. A visited triangle has exactly
two selected ports; its replacement is the unique edge joining those ports.
All incidence statements below concern the original cities and edge bags. -/
namespace OrdinaryRainbowTriangleSwap
open OrdinaryColors OrdinaryRainbowNetworkInput OrdinaryRainbowComponents Finset
open scoped BigOperators

def links {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) :=
  (List.finRange m.length).filter (fun e => decide (left pm e ≠ right pm e) &&
    frozen cs (left pm e) && frozen cs (right pm e))

def start {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten) :=
  (paint (network pm) (links pm)).side

theorem intersection (xs ys : List Nat) (nx : xs.Nodup) (ny : ys.Nodup) :
    (xs.filter ys.contains).Perm (ys.filter xs.contains) := by
  apply (List.perm_ext_iff_of_nodup (nx.filter _) (ny.filter _)).mpr
  intro v; simp [and_comm]

theorem city_ends {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten)
    (e : ID m) : (m.get e).1 ∈ cs.flatten ∧ (m.get e).2 ∈ cs.flatten := by
  constructor <;> apply pm.mem_iff.mp <;> apply List.mem_flatMap.mpr <;>
    exact ⟨m.get e,List.get_mem _ e.val e.isLt,by simp⟩

theorem degree_on {cs : List (List Nat)} {m : List Edge} (pm : (endpoints m).Perm cs.flatten)
    (distinct : cs.flatten.Nodup) (i : Row cs) (ids : List (ID m)) (unique : ids.Nodup) :
    ((endpoints (ids.map m.get)).filter (cs.get i).contains).length =
      degree (network pm) i ids.toFinset := by
  induction ids with
  | nil => simp [degree,endpoints]
  | cons e ids ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp unique
    have ne : e∉ids.toFinset := by simpa using no
    have l : left pm e = i ↔ (m.get e).1∈cs.get i := owner_iff cs distinct _ (city_ends pm e).1 i
    have r : right pm e = i ↔ (m.get e).2∈cs.get i := owner_iff cs distinct _ (city_ends pm e).2 i
    have step := ih tail
    change (([ (m.get e).1,(m.get e).2 ] ++ endpoints (ids.map m.get)).filter _).length = _
    rw [List.filter_append,List.length_append,step]
    simp only [degree,List.toFinset_cons,Finset.sum_insert ne,incidence_eq,network]
    by_cases lx : left pm e = i <;> by_cases rx : right pm e = i <;>
      simp_all [List.filter_cons]

def side (p : Nat → Bool) (c : List Nat) :=
  match c.filter p with
  | [a,b] => [edge a b]
  | _ => []

private theorem row_ends (p : Nat → Bool) (c : List Nat) (len : (c.filter p).length=0 ∨ (c.filter p).length=2) :
    (endpoints (side p c)).Perm (c.filter p) := by
  unfold side
  generalize eq : c.filter p = s at *
  cases s with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp at len
    | cons b ys =>
      cases ys with
      | nil =>
        by_cases le : a≤b
        · simp [endpoints,edge,Nat.min_eq_left le,Nat.max_eq_right le]
        · have rev : b≤a := by omega
          simpa [endpoints,edge,Nat.min_eq_right rev,Nat.max_eq_left rev] using List.Perm.swap a b []
      | cons => simp at len

private theorem local_edges (p : Nat → Bool) (c : List Nat) (len : c.length=3) :
    ∀ e∈side p c, e∈circuit c := by
  match c with
  | [a,b,d] =>
    have sym : edge d a=edge a d := by simp [edge,Nat.min_comm,Nat.max_comm]
    cases A : p a <;> cases B : p b <;> cases D : p d <;> simp [side,A,B,D,circuit,walkEdges,sym]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem bag_ends (p : Nat → Bool) (cs : List (List Nat))
    (ok : ∀ c∈cs, (c.filter p).length=0 ∨ (c.filter p).length=2) :
    (endpoints (cs.flatMap (side p))).Perm (cs.flatten.filter p) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have a := row_ends p c (ok c (by simp))
    have b := ih (fun d hd => ok d (by simp [hd]))
    simpa [endpoints,List.filter_append] using a.append b

theorem sub_ends {a b : List Edge} (h : a.Sublist b) : (endpoints a).Sublist (endpoints b) := by
  induction h with
  | slnil => exact .slnil
  | cons e _ ih => exact (ih.cons e.2).cons e.1
  | cons₂ e _ ih => exact (ih.cons₂ e.2).cons₂ e.1

theorem simple_port_list (es : List Edge) (nd : (endpoints es).Nodup) : es.Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have p := List.nodup_cons.mp nd
    have q := List.nodup_cons.mp p.2
    exact List.nodup_cons.mpr ⟨fun h => p.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e,h,by simp⟩)),ih q.2⟩

theorem ports_of_edge {e : Edge} {c : List Nat} (he : e∈circuit c) : e.1∈c ∧ e.2∈c := by
  have ends (i j : Nat) : ((edge i j).1=i ∨ (edge i j).1=j) ∧ ((edge i j).2=i ∨ (edge i j).2=j) := by
    rcases Nat.le_total i j with h|h
    · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
    · simp [edge,Nat.min_eq_right h,Nat.max_eq_left h]
  have walk (a z : Nat) (xs : List Nat) (h : e∈walkEdges a xs z) :
      e.1∈a::(xs++[z]) ∧ e.2∈a::(xs++[z]) := by
    induction xs generalizing a with
    | nil =>
      obtain rfl : e=edge a z := by simpa [walkEdges] using h
      simpa using ends a z
    | cons b xs ih =>
      rcases List.mem_cons.mp h with rfl|rem
      · obtain ⟨l,r⟩ := ends a b; rcases l with l|l <;> rcases r with r|r <;> simp [l,r]
      · obtain ⟨l,r⟩ := ih b rem; exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩
  cases c with
  | nil => contradiction
  | cons a xs =>
    have h := walk a a xs he
    simp at h ⊢
    tauto

/-- Combinatorial output suitable for comparing the two source optimizers. -/
theorem exchange {cs : List (List Nat)} {m : List Edge}
    (nd : cs.flatten.Nodup) (pm : (endpoints m).Perm cs.flatten)
    (external : ∀ i : Row cs, (cs.get i).length=3 → ∀ e : ID m,
      (m.get e).1∈cs.get i → (m.get e).2∉cs.get i)
    (bad : Eulerian (network pm) (links pm)) :
    ∃ B R : List Edge, B≠[] ∧ B⊆m ∧ B.Nodup ∧ R⊆cs.flatMap circuit ∧ R.Nodup ∧
      (endpoints R).Perm (endpoints B) ∧ (∀ e∈B, e∉cs.flatMap circuit) ∧ (∀ e∈R, e∉m) := by
  obtain ⟨X,notempty,live,even⟩ := bad
  let ids := (List.finRange m.length).filter (fun e => decide (e∈X))
  let B := ids.map m.get
  let use := (endpoints B).contains
  let R := cs.flatMap (side use)
  have incl (e : ID m) : e∈ids ↔ e∈X := by simp [ids]
  have setEq : ids.toFinset=X := by ext e; simp [incl]
  have idu : ids.Nodup := (List.nodup_finRange _).filter _
  have sub : B.Sublist m := by
    have adr : (List.finRange m.length).map m.get = m := by apply List.ext_getElem <;> simp
    have h : B.Sublist ((List.finRange m.length).map m.get) := (List.filter_sublist ..).map m.get
    simpa only [adr] using h
  have baseND := pm.nodup_iff.mpr nd
  have bn : (endpoints B).Nodup := (sub_ends sub).nodup baseND
  have lives (e : ID m) (he : e∈ids) : left pm e ≠ right pm e ∧
      (cs.get (left pm e)).length=3 ∧ (cs.get (right pm e)).length=3 := by
    have z := (List.mem_filter.mp (live e ((incl e).mp he))).2
    simpa [frozen,and_assoc] using z
  have membership (v : Nat) (h : v∈endpoints B) : ∃ e∈ids, v=(m.get e).1 ∨ v=(m.get e).2 := by
    obtain ⟨j,hj,atEnd⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    exact ⟨e,he,by simpa using atEnd⟩
  have atLeft (e : ID m) (i : Row cs) : left pm e=i ↔ (m.get e).1∈cs.get i :=
    owner_iff cs nd _ (city_ends pm e).1 i
  have atRight (e : ID m) (i : Row cs) : right pm e=i ↔ (m.get e).2∈cs.get i :=
    owner_iff cs nd _ (city_ends pm e).2 i
  have tri (i : Row cs) (v : Nat) (here : v∈cs.get i) (used : use v=true) : (cs.get i).length=3 := by
    obtain ⟨e,he,l|r⟩ := membership v (by simpa [use] using used)
    · rw [l] at here; exact (atLeft e i).mpr here ▸ (lives e he).2.1
    · rw [r] at here; exact (atRight e i).mpr here ▸ (lives e he).2.2
  have count (c : List Nat) (hc : c∈cs) : (c.filter use).length=0 ∨ (c.filter use).length=2 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    by_cases yes : ∃ v∈cs.get i, use v=true
    · obtain ⟨v,hv,used⟩ := yes
      have l := tri i v hv used
      have le : ((cs.get i).filter use).length ≤ (cs.get i).length := (List.filter_sublist _).length_le
      have eq := (intersection (cs.get i) (endpoints B) ((List.nodup_flatten.mp nd).1 _ (List.get_mem ..)) bn).length_eq
      have d := degree_on pm nd i ids idu
      rw [setEq] at d
      have p := even i
      change ((cs.get i).filter use).length = ((endpoints B).filter (cs.get i).contains).length at eq
      change ((endpoints B).filter (cs.get i).contains).length = degree (network pm) i X at d
      omega
    · left; rw [List.filter_eq_nil_iff.mpr (fun x hx h => yes ⟨x,hx,h⟩)]; rfl
  have rowActive (c : List Nat) (hc : c∈cs) (e : Edge) (h : e∈side use c) : c.length=3 := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    by_contra fail
    have no : (cs.get i).filter use=[] := List.filter_eq_nil_iff.mpr (fun v hv yes => fail (tri i v hv yes))
    unfold side at h; rw [no] at h; contradiction
  have subsetR (e : Edge) (he : e∈R) : e∈cs.flatMap circuit := by
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨c,hc,local_edges use c (rowActive c hc e h) e h⟩
  have subsetV : endpoints B ⊆ cs.flatten := fun _ h => pm.mem_iff.mp ((sub_ends sub).subset h)
  have paired : (endpoints R).Perm (endpoints B) := by
    apply (bag_ends use cs count).trans
    apply (List.perm_ext_iff_of_nodup (nd.filter _) bn).mpr
    intro x; rw [List.mem_filter]; constructor
    · intro h; simpa [use] using h.2
    · intro h; exact ⟨subsetV h,by simpa [use] using h⟩
  have nonempty : B≠[] := by
    obtain ⟨e,he⟩ := notempty; intro none
    have h : m.get e∈B := List.mem_map.mpr ⟨e,(incl e).mpr he,rfl⟩
    rw [none] at h; contradiction
  refine ⟨B,R,nonempty,sub.subset,simple_port_list B bn,subsetR,simple_port_list R (paired.nodup_iff.mpr bn),paired,?_,?_⟩
  · intro j hj inside
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hj
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp inside
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    obtain ⟨a,b⟩ := ports_of_edge h
    exact (lives e he).1 (((atLeft e i).mpr a).trans ((atRight e i).mpr b).symm)
  · intro j hj matched
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp hj
    obtain ⟨e,eq⟩ := List.mem_iff_get.mp matched
    have len := rowActive c hc j h
    obtain ⟨a,b⟩ := ports_of_edge (local_edges use c len j h)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hc
    rw [←eq,←hi] at a b
    exact external i (hi ▸ len) e a b

/-- The triangle sides needed by the rainbow reservations are constructed
from the actual lists on every separated pair of optimal input selections.
The other rows can have arbitrary sizes. -/
theorem triangle_sides {n : Nat} (w : TourAlgorithm.Weights)
    (sym : ∀ i j, w i j=w j i) (sep : OrdinaryTieBreaking.Separated n w)
    (cs : List (List Nat)) (m : List Edge)
    (cover : OrdinaryKiteFree.MaximumCover w (List.range n) cs)
    (perfect : (endpoints m).Perm (List.range n))
    (normM : ∀ e∈m, e.1≤e.2)
    (maxM : ∀ z, (endpoints z).Perm (List.range n) → edgeWeight w z ≤ edgeWeight w m)
    (external : ∀ i : Row cs, (cs.get i).length=3 → ∀ e : ID m,
      (m.get e).1∈cs.get i → (m.get e).2∉cs.get i) :
    let pm := perfect.trans cover.1.symm
    TriangleSides cs m (start pm) := by
  let pm := perfect.trans cover.1.symm
  change TriangleSides cs m (start pm)
  have nd := cover.1.nodup_iff.mpr (List.nodup_range n)
  have simple : (links pm).Nodup := (List.nodup_finRange _).filter _
  rcases proper_or_eulerian (network pm) (links pm) simple with color|bad
  · intro i j e diff shortI shortJ hitI hitJ
    have l : left pm e = i := (owner_iff cs nd _ (city_ends pm e).1 i).mpr hitI
    have r : right pm e = j := (owner_iff cs nd _ (city_ends pm e).2 j).mpr hitJ
    have he : e∈links pm := by simpa [links,l,r,diff,frozen] using And.intro shortI shortJ
    have prop := color e he
    change start pm (left pm e) ≠ start pm (right pm e) at prop
    simpa [l,r] using prop
  · obtain ⟨B,R,ne,subB,ndB,subR,ndR,ends,disj,_⟩ := exchange nd pm external bad
    exact False.elim (OrdinaryEulerianSwap.excludes w sym sep cs m B R cover perfect normM maxM
      ne subB ndB subR ndR ends disj)

end OrdinaryRainbowTriangleSwap
#print axioms OrdinaryRainbowTriangleSwap.exchange
#print axioms OrdinaryRainbowTriangleSwap.triangle_sides
