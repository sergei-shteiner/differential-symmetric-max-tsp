import OrdinaryInitialOptimization
import OrdinaryCoverTour
import Mathlib.Data.Finset.Sort

/-! The simple complete graph on the labelled cities, in the representation
required by Tutte's degree-factor gadget. Projecting its selected edges is
executable and produces the cycle and matching formats used by the ordinary
algorithm. -/
namespace OrdinaryInitialOptimization
open OrdinaryFactor OrdinaryDual OrdinaryColors TourAlgorithm
open scoped BigOperators

/-- Lexicographic order gives deterministic output when a selected edge set
is converted to a list. Only the smaller-to-larger orientation exists. -/
abbrev EdgeId (n : Nat) := {e : Lex (Fin n × Fin n) // (ofLex e).1 < (ofLex e).2}

def complete (n : Nat) : Ends (Fin n) (EdgeId n) :=
  ⟨fun e => (ofLex e.val).1, fun e => (ofLex e.val).2⟩

def label {n : Nat} (e : EdgeId n) : Edge :=
  ((complete n).left e |>.val, (complete n).right e |>.val)

private theorem label_inj {n : Nat} : Function.Injective (@label n) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

def edgeList {n : Nat} (X : Finset (EdgeId n)) : List Edge :=
  (X.sort (· ≤ ·)).map label

theorem edgeList_strict {n : Nat} (X : Finset (EdgeId n)) :
    ∀ e ∈ edgeList X, e.1 < e.2 := by
  intro e h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact i.property

theorem unique_list {n : Nat} (X : Finset (EdgeId n)) : (edgeList X).Nodup :=
  (Finset.sort_nodup _ _).map label_inj

private theorem listSum {α β : Type*} [DecidableEq α] [AddCommMonoid β] (l : List α)
    (f : α → β) (h : l.Nodup) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp [ih hl,ha]

private theorem incidence {n : Nat} (X : Finset (EdgeId n)) (x : Nat) :
    (endpoints (edgeList X)).count x =
      ∑ e ∈ X, ((if (label e).1 = x then 1 else 0 : Nat) + (if (label e).2 = x then 1 else 0)) := by
  let f (e : EdgeId n) := ((if (label e).1 = x then 1 else 0 : Nat) +
      (if (label e).2 = x then 1 else 0))
  have aux (l : List (EdgeId n)) : (endpoints (l.map label)).count x = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change ([ (label a).1, (label a).2 ] ++ endpoints (l.map label)).count x = _
      simp [f,List.count_cons,ih,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  unfold edgeList
  rw [aux,listSum _ _ (Finset.sort_nodup _ _),Finset.sort_toFinset]

theorem selected_degree {n k : Nat} (X : Finset (EdgeId n))
    (h : Feasible (complete n) (fun _ => k) X) (x : Nat) :
    (endpoints (edgeList X)).count x = k * (List.range n).count x := by
  rw [incidence]
  by_cases small : x < n
  · have one := List.count_eq_one_of_mem (List.nodup_range n) (List.mem_range.mpr small)
    rw [one,Nat.mul_one]
    convert h ⟨x,small⟩ using 1
    apply Finset.sum_congr rfl
    intro e _
    simp [label,degreeAt,Fin.ext_iff,eq_comm]
  · have zero := List.count_eq_zero.mpr (fun h => small (List.mem_range.mp h))
    rw [zero,Nat.mul_zero]
    apply Finset.sum_eq_zero
    intro e _
    have hl := ((complete n).left e).isLt
    have hr := ((complete n).right e).isLt
    simp [label,show ((complete n).left e).val ≠ x by omega,
      show ((complete n).right e).val ≠ x by omega]

/-- Every feasible matching of the degree-two gadget yields a genuine cover
of all n cities; the cycle lists preserve the exact selected edge multiset. -/
theorem projected_cover {n : Nat} (M : Perfect (complete n) (fun _ => 2)) :
    let es := edgeList (chosen M)
    ((circuits es).flatMap circuit).Perm es ∧ (circuits es).flatten.Perm (List.range n) ∧
      ∀ s ∈ circuits es, 3 ≤ s.length :=
  circuits_spec _ _ (edgeList_strict _) (unique_list _) (selected_degree _ (projection M))

/-- Degree one yields each city exactly once as a matching endpoint. -/
theorem projected_matching {n : Nat} (M : Perfect (complete n) (fun _ => 1)) :
    (endpoints (edgeList (chosen M))).Perm (List.range n) := by
  apply List.perm_iff_count.mpr
  intro x
  simpa using selected_degree _ (projection M) x

private theorem endpoint_mem {es : List Edge} {e : Edge} (h : e ∈ es) :
    e.1 ∈ endpoints es ∧ e.2 ∈ endpoints es := by
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨e,h,by simp⟩

private theorem represents {n : Nat} (es : List Edge) (strict : ∀ e ∈ es, e.1 < e.2)
    (bound : ∀ e ∈ es, e.2 < n) (unique : es.Nodup) :
    ∃ X : Finset (EdgeId n), (edgeList X).Perm es := by
  let X : Finset (EdgeId n) := Finset.univ.filter (fun i => label i ∈ es)
  refine ⟨X,(List.perm_ext_iff_of_nodup (unique_list X) unique).mpr ?_⟩
  intro e
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := (Finset.mem_sort _).mp hi
    exact (Finset.mem_filter.mp this).2
  · intro h
    let u : Fin n := ⟨e.1,lt_trans (strict e h) (bound e h)⟩
    let v : Fin n := ⟨e.2,bound e h⟩
    let i : EdgeId n := ⟨toLex (u,v),strict e h⟩
    have lab : label i = e := rfl
    refine List.mem_map.mpr ⟨i,(Finset.mem_sort _).mpr ?_,lab⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lab ▸ h⟩

def price {n : Nat} (w : Weights) (i : EdgeId n) : ℚ := w (label i).1 (label i).2

private theorem cost {n : Nat} (X : Finset (EdgeId n)) (w : Weights) :
    (edgeWeight w (edgeList X) : ℚ) = ∑ e ∈ X, price w e := by
  let f (i : EdgeId n) := w (label i).1 (label i).2
  have aux (l : List (EdgeId n)) : edgeWeight w (l.map label) = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (f a + ·) ih
  unfold edgeList
  rw [aux,listSum _ _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  simp [price,f]

private theorem realizes_degree {n k : Nat} (es : List Edge) (strict : ∀ e ∈ es, e.1 < e.2)
    (unique : es.Nodup) (deg : ∀ x, (endpoints es).count x = k*(List.range n).count x) :
    ∃ X : Finset (EdgeId n), (edgeList X).Perm es ∧ Feasible (complete n) (fun _ => k) X := by
  have bound (e : Edge) (h : e ∈ es) : e.2 < n := by
    by_contra outside
    have pos := List.count_pos_iff.mpr (endpoint_mem h).2
    have z := List.count_eq_zero.mpr (fun hm => outside (List.mem_range.mp hm))
    rw [deg,z,Nat.mul_zero] at pos; omega
  obtain ⟨X,eq⟩ := represents es strict bound unique
  have feasible : Feasible (complete n) (fun _ => k) X := by
    intro i
    have hit := (eq.flatMap_right (fun e => [e.1,e.2])).count_eq i.val
    change (endpoints (edgeList X)).count i.val = (endpoints es).count i.val at hit
    rw [incidence,deg,List.count_eq_one_of_mem (List.nodup_range _) (List.mem_range.mpr i.isLt),
      Nat.mul_one] at hit
    convert hit using 1
    apply Finset.sum_congr rfl
    intro e _
    simp [label,degreeAt,Fin.ext_iff,eq_comm]
  exact ⟨X,eq,feasible⟩

/-- Comparison with an arbitrary canonical simple edge list of the requested
degree. The only optimization hypothesis refers to the ordinary weighted
perfect matching on the explicit Tutte gadget. -/
theorem dominates_edges {n k : Nat} (w : Weights) (M : Perfect (complete n) (fun _ => k))
    (best : ∀ T : Perfect (complete n) (fun _ => k), matchingWeight (price w) T ≤ matchingWeight (price w) M)
    (es : List Edge) (strict : ∀ e ∈ es, e.1 < e.2) (unique : es.Nodup)
    (deg : ∀ x, (endpoints es).count x = k*(List.range n).count x) :
    edgeWeight w es ≤ edgeWeight w (edgeList (chosen M)) := by
  obtain ⟨X,eq,feasible⟩ := realizes_degree es strict unique deg
  have opt := (max_weight_factor (price w) M best).2 X feasible
  rw [←cost,←cost] at opt
  have same : edgeWeight w (edgeList X) = edgeWeight w es := PathSplice.total_perm _ eq
  rw [same] at opt
  exact_mod_cast opt

private theorem ordered_edge {a b : Nat} (h : a ≠ b) : (edge a b).1 < (edge a b).2 := by
  unfold edge
  rcases Nat.lt_or_gt_of_ne h with h|h
  · simpa [Nat.min_eq_left h.le,Nat.max_eq_right h.le]
  · simpa [Nat.min_eq_right h.le,Nat.max_eq_left h.le]

private theorem open_strict (a : Nat) (xs : List Nat) (z : Nat)
    (simple : (a :: (xs ++ [z])).Nodup) : ∀ e ∈ walkEdges a xs z, e.1 < e.2 := by
  induction xs generalizing a with
  | nil =>
    intro e he
    have ne : a ≠ z := by simpa using simple
    simpa [List.mem_singleton.mp he] using ordered_edge ne
  | cons b xs ih =>
    obtain ⟨ha,tail⟩ := List.nodup_cons.mp simple
    intro e he
    obtain rfl|hs := List.mem_cons.mp he
    · exact ordered_edge (fun h => ha (by simp [h]))
    · exact ih b tail _ hs

private theorem closed_strict (s : List Nat) (nd : s.Nodup) (sz : 3 ≤ s.length) :
    ∀ e ∈ circuit s, e.1 < e.2 := by
  match s with
  | [] | [_] => simp at sz
  | a::b::xs =>
    have tail : ((b::xs)++[a]).Nodup :=
      (List.perm_append_comm (l₁:=[a]) (l₂:=b::xs)).nodup_iff.mp nd
    intro e he
    obtain rfl|hs := List.mem_cons.mp he
    · exact ordered_edge (fun h => (List.nodup_cons.mp nd).1 (by simp [h]))
    · exact open_strict b xs a tail _ hs

private theorem first_in_cycle {s : List Nat} {e : Edge} (he : e ∈ circuit s) : e.1 ∈ s := by
  have pos := List.count_pos_iff.mpr (endpoint_mem he).1
  have cnt := cover_incidence [s] e.1
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatten_cons,List.flatten_nil] at cnt
  apply List.count_pos_iff.mp
  omega

/-- The city-level edge list of a feasible cycle cover has one canonical
orientation per edge and never repeats an edge, across all components. -/
theorem cover_simple {n : Nat} (cs : List (List Nat)) (perm : cs.flatten.Perm (List.range n))
    (sz : ∀ s ∈ cs, 3 ≤ s.length) :
    (∀ e ∈ cs.flatMap circuit, e.1 < e.2) ∧ (cs.flatMap circuit).Nodup := by
  obtain ⟨simple,separate⟩ := List.nodup_flatten.mp (perm.nodup_iff.mpr (List.nodup_range n))
  constructor
  · intro e he
    obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp he
    exact closed_strict s (simple s hs) (sz s hs) e hm
  · apply List.nodup_flatMap.mpr
    constructor
    · intro s hs
      exact OrdinaryCoverTour.simple_cycle s (simple s hs) (sz s hs)
    · apply separate.imp
      intro a b disj
      apply List.disjoint_left.mpr
      intro e he hf
      exact List.disjoint_left.mp disj (first_in_cycle he) (first_in_cycle hf)

/-- All feasible cycle listings, in the same quantifiers as
`OrdinaryColors.cover_bound`, are dominated by the projected optimum. -/
theorem cover_max {n : Nat} (w : Weights) (M : Perfect (complete n) (fun _ => 2))
    (best : ∀ T : Perfect (complete n) (fun _ => 2), matchingWeight (price w) T ≤ matchingWeight (price w) M)
    (cs : List (List Nat)) (perm : cs.flatten.Perm (List.range n)) (sz : ∀ s ∈ cs, 3 ≤ s.length) :
    edgeWeight w (cs.flatMap circuit) ≤ edgeWeight w (edgeList (chosen M)) := by
  obtain ⟨strict,nd⟩ := cover_simple cs perm sz
  apply dominates_edges w M best _ strict nd
  intro x
  rw [cover_incidence,perm.count_eq]

private def canonical (e : Edge) := edge e.1 e.2

private theorem canon_endpoints (es : List Edge) : (endpoints (es.map canonical)).Perm (endpoints es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    apply List.Perm.append _ ih
    rcases Nat.le_total e.1 e.2 with h|h
    · simp [canonical,edge,Nat.min_eq_left h,Nat.max_eq_right h]
    · simp only [canonical,edge,Nat.min_eq_right h,Nat.max_eq_left h]
      exact List.Perm.swap _ _ _

private theorem canon_score (w : Weights) (sym : ∀ i j, w i j = w j i) (es : List Edge) :
    edgeWeight w (es.map canonical) = edgeWeight w es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg₂ (·+·) (edge_score w sym e.1 e.2) ih

private theorem endpoints_nodup_edges {es : List Edge} (nd : (endpoints es).Nodup) : es.Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨_,clear⟩ := List.nodup_cons.mp nd
    obtain ⟨out,tail⟩ := List.nodup_cons.mp clear
    exact List.nodup_cons.mpr ⟨fun h => out (endpoint_mem h).2,ih tail⟩

/-- The matching domination accepts either orientation in a comparison list. -/
theorem matching_max {n : Nat} (w : Weights) (sym : ∀ i j, w i j = w j i)
    (M : Perfect (complete n) (fun _ => 1))
    (best : ∀ T : Perfect (complete n) (fun _ => 1), matchingWeight (price w) T ≤ matchingWeight (price w) M)
    (es : List Edge) (perm : (endpoints es).Perm (List.range n)) :
    edgeWeight w es ≤ edgeWeight w (edgeList (chosen M)) := by
  rw [←canon_score w sym es]
  have nodes := (canon_endpoints es).trans perm
  have simple := perm.nodup_iff.mpr (List.nodup_range n)
  apply dominates_edges w M best
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have two := (List.nodup_flatMap.mp simple).1 f hf
    apply ordered_edge
    simpa using two
  · exact endpoints_nodup_edges (nodes.nodup_iff.mpr (List.nodup_range n))
  · intro x; simpa using nodes.count_eq x

private theorem maximum_of_feasible {n k : Nat} (w : Weights) (X : Finset (EdgeId n))
    (ok : Feasible (complete n) (fun _ => k) X) :
    ∃ M : Perfect (complete n) (fun _ => k),
      ∀ T : Perfect (complete n) (fun _ => k), matchingWeight (price w) T ≤ matchingWeight (price w) M := by
  classical
  let all : Finset (Finset (EdgeId n)) := Finset.univ.filter (Feasible (complete n) (fun _ => k))
  have mem (Y : Finset (EdgeId n)) : Y ∈ all ↔ Feasible (complete n) (fun _ => k) Y := by simp [all]
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image all (fun Z => ∑ e ∈ Z, price w e) ⟨X,(mem X).mpr ok⟩
  obtain ⟨M,sel⟩ := (feasible_iff (complete n) (fun _ => k) Y).mp ((mem Y).mp hy)
  refine ⟨M,fun T => ?_⟩
  simp only [matchingWeight_eq,sel]
  exact best (chosen T) ((mem _).mpr (projection T))

/-- The city order itself supplies a feasible two-factor. -/
theorem cover_exists {n : Nat} (w : Weights) (large : 3 ≤ n) :
    ∃ M : Perfect (complete n) (fun _ => 2),
      ∀ T : Perfect (complete n) (fun _ => 2), matchingWeight (price w) T ≤ matchingWeight (price w) M := by
  let s := List.range n
  have nd : s.Nodup := List.nodup_range n
  have length : 3 ≤ s.length := by simpa [s] using large
  obtain ⟨X,_,ok⟩ := realizes_degree (k:=2) (n:=n) (circuit s) (closed_strict s nd length)
    (OrdinaryCoverTour.simple_cycle s nd length)
    (fun x => by simpa [s] using cover_incidence [s] x)
  exact maximum_of_feasible w X ok

private theorem pairable (s : List Nat) (even : s.length % 2 = 0) : ∃ es, endpoints es = s := by
  match s with
  | [] => exact ⟨[],rfl⟩
  | [_] => simp at even
  | a::b::xs =>
    obtain ⟨es,h⟩ := pairable xs (by simp at even; omega)
    exact ⟨(a,b)::es,congrArg (fun l => a::b::l) h⟩

/-- Pairing consecutive cities supplies a feasible one-factor for any even
order. These finite maximum theorems do not give a polynomial implementation. -/
theorem matching_exists {n : Nat} (w : Weights) (even : n % 2 = 0) :
    ∃ M : Perfect (complete n) (fun _ => 1),
      ∀ T : Perfect (complete n) (fun _ => 1), matchingWeight (price w) T ≤ matchingWeight (price w) M := by
  obtain ⟨es,eq⟩ := pairable (List.range n) (by simpa using even)
  have simple : (endpoints es).Nodup := eq ▸ List.nodup_range n
  have perm := canon_endpoints es
  rw [eq] at perm
  obtain ⟨X,_,ok⟩ := realizes_degree (k:=1) (n:=n) (es.map canonical)
    (by intro e he
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
        exact ordered_edge (by simpa using (List.nodup_flatMap.mp simple).1 f hf))
    (endpoints_nodup_edges (perm.nodup_iff.mpr (List.nodup_range n)))
    (fun x => by simpa using perm.count_eq x)
  exact maximum_of_feasible w X ok

private def city? (n x : Nat) : Option (Fin n) :=
  if h : x < n then some ⟨x,h⟩ else none

private theorem typeCycle {n : Nat} (s : List Nat) (bounded : ∀ x ∈ s, x < n) :
    (s.filterMap (city? n)).map Fin.val = s := by
  induction s with
  | nil => rfl
  | cons a xs ih =>
    have inside := bounded a (List.mem_cons_self ..)
    simp [city?,inside,List.filterMap_cons]
    exact ih (fun x hx => bounded x (.tail _ hx))

/-- The city type expected by the relaxed gadget constructor. -/
def cyclesOf {n : Nat} (M : Perfect (complete n) (fun _ => 2)) : List (List (Fin n)) :=
  (circuits (edgeList (chosen M))).map (List.filterMap (city? n))

theorem cyclesOf_labels {n : Nat} (M : Perfect (complete n) (fun _ => 2)) :
    (cyclesOf M).map (List.map Fin.val) = circuits (edgeList (chosen M)) := by
  have pm := (projected_cover M).2.1
  unfold cyclesOf
  rw [List.map_map]
  conv_rhs => rw [←List.map_id (circuits (edgeList (chosen M)))]
  apply List.map_congr_left
  intro s hs
  exact typeCycle s (fun x hx =>
    List.mem_range.mp (pm.mem_iff.mp (List.mem_flatten.mpr ⟨s,hs,hx⟩)))

theorem cyclesOf_unique {n : Nat} (M : Perfect (complete n) (fun _ => 2)) :
    (cyclesOf M).flatten.Nodup := by
  have nodup := (projected_cover M).2.1.nodup_iff.mpr (List.nodup_range n)
  rw [←cyclesOf_labels M] at nodup
  exact List.Nodup.of_map Fin.val (by simpa only [List.map_flatten] using nodup)

theorem cyclesOf_edges {n : Nat} (M : Perfect (complete n) (fun _ => 2)) :
    ((cyclesOf M).flatMap (fun c => circuit (c.map Fin.val))).Perm (edgeList (chosen M)) := by
  have e := (projected_cover M).1
  rwa [←cyclesOf_labels M,List.flatMap_map] at e

theorem cyclesOf_max {n : Nat} (w : Weights) (M : Perfect (complete n) (fun _ => 2))
    (best : ∀ T : Perfect (complete n) (fun _ => 2), matchingWeight (price w) T ≤ matchingWeight (price w) M)
    (cs : List (List Nat)) (perm : cs.flatten.Perm (List.range n)) (sz : ∀ s ∈ cs, 3 ≤ s.length) :
    edgeWeight w (cs.flatMap circuit) ≤
      edgeWeight w ((cyclesOf M).flatMap (fun c => circuit (c.map Fin.val))) := by
  have same : edgeWeight w _ = edgeWeight w _ := PathSplice.total_perm _ (cyclesOf_edges M)
  rw [same]
  exact cover_max w M best cs perm sz

theorem initial_gadget_order (n k : Nat) :
    Fintype.card (Node (fun _ : Fin n => k) (EdgeId n)) ≤ n*k + 2*(n*n) := by
  have size := Fintype.card_le_of_injective (fun i : EdgeId n => ofLex i.val) (by
    intro a b h; exact Subtype.ext h)
  change Fintype.card (EdgeId n) ≤ Fintype.card (Fin n × Fin n) at size
  simp only [Fintype.card_prod,Fintype.card_fin] at size
  rw [gadget_order]
  simp [size]

end OrdinaryInitialOptimization
#print axioms OrdinaryInitialOptimization.projected_cover
#print axioms OrdinaryInitialOptimization.projected_matching
#print axioms OrdinaryInitialOptimization.cover_max
#print axioms OrdinaryInitialOptimization.matching_max
#print axioms OrdinaryInitialOptimization.cyclesOf_unique
#print axioms OrdinaryInitialOptimization.cyclesOf_max
#print axioms OrdinaryInitialOptimization.cover_exists
#print axioms OrdinaryInitialOptimization.matching_exists
#print axioms OrdinaryInitialOptimization.initial_gadget_order
