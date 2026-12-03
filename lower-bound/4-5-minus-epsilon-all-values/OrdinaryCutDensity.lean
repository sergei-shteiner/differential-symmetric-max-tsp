import OrdinaryCoverTour
import Mathlib.Data.Finset.Prod

/-! Cut counts in the multigraph consisting of two covers, two matchings and
one balanced rounding of the selected half edges. A single is recorded as an
ordered pair, with the selected incidence first. -/
namespace OrdinaryCutDensity
open OrdinaryColors OrdinaryCoverTour

def num (S : Finset Nat) (xs : List Nat) := (xs.filter (· ∈ S)).length
def inner (S : Finset Nat) (es : List Edge) :=
  (es.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).length

private theorem ncons (S : Finset Nat) (a : Nat) (xs : List Nat) :
    num S (a::xs) = (if a ∈ S then 1 else 0) + num S xs := by
  by_cases h : a ∈ S <;> simp [num,h,Nat.add_comm]

private theorem econs (S : Finset Nat) (a b : Nat) (es : List Edge) :
    inner S (edge a b::es) = (if a∈S ∧ b∈S then 1 else 0) + inner S es := by
  by_cases le : a≤b
  · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le,inner,List.filter_cons]
    split <;> simp [Nat.add_comm]
  · have ge : b≤a := by omega
    simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,inner,List.filter_cons,and_comm]
    split <;> simp_all [Nat.add_comm]

private theorem walk_bound (S : Finset Nat) (a z : Nat) (xs : List Nat) :
    inner S (walkEdges a xs z) ≤ num S (a::xs) ∧
    (inner S (walkEdges a xs z) = num S (a::xs) → a∈S → ∀ v ∈ xs, v∈S) := by
  induction xs generalizing a with
  | nil =>
    rw [walkEdges,econs,ncons]
    by_cases h : a∈S <;> simp [inner,num,h]
    split <;> decide
  | cons b xs ih =>
    obtain ⟨le,strict⟩ := ih b
    rw [walkEdges,econs,ncons]
    constructor
    · by_cases ha : a∈S <;> by_cases hb : b∈S <;> simp [ha,hb] <;> omega
    · intro eq ha v hv
      have hb : b∈S := by by_contra hb; simp [ha,hb] at eq; omega
      simp only [ha,hb,and_self,if_true] at eq
      rcases List.mem_cons.mp hv with h|h
      · exact h ▸ hb
      · exact strict (by omega) hb v h

theorem rim_bound (S : Finset Nat) (xs : List Nat) :
    inner S (cycleEdges xs) ≤ num S xs := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons a xs => exact (walk_bound S a a xs).1

theorem rim_strict (S : Finset Nat) (xs : List Nat) (hit : ∃ a∈xs,a∈S) (miss : ∃ b∈xs,b∉S) :
    inner S (cycleEdges xs) < num S xs := by
  obtain ⟨a,ma,sa⟩ := hit
  obtain ⟨b,mb,sb⟩ := miss
  obtain ⟨ys,perm,arcs⟩ := cut_at xs a ma
  have n := (perm.filter (·∈S)).length_eq
  have c := (arcs.filter (fun e : Edge => e.1 ∈ S ∧ e.2 ∈ S)).length_eq
  change num S (a::ys) = num S xs at n
  change inner S (walkEdges a ys a) = inner S (cycleEdges xs) at c
  rw [←n,←c]
  obtain ⟨le,force⟩ := walk_bound S a a ys
  refine lt_of_le_of_ne le ?_
  intro eq
  rcases List.mem_cons.mp (perm.mem_iff.mpr mb) with e|e
  · exact sb (e ▸ sa)
  · exact sb (force eq sa b e)

/-- The chosen and complementary singles of each kite have equal sizes.
The ordered pairs record the original active ends, including in the
complement whose edges are absent from this rounding. A cycle without any
single edges has both lists empty. -/
structure Row where
  cities : List Nat
  chosen : List Edge
  other : List Edge
  balanced : chosen.length = other.length
  cap : chosen.length ≤ 3
  local_ends : ∀ e ∈ chosen ++ other, e.1 ∈ cities ∧ e.2 ∈ cities

def active (r : Row) := (r.chosen ++ r.other).map Prod.fst

private theorem active_inside (S : Finset Nat) (es : List Edge) :
    inner S es ≤ num S (es.map Prod.fst) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    rw [List.map_cons,ncons]
    by_cases ha : e.1 ∈ S <;> by_cases hb : e.2 ∈ S <;> simp [inner,ha,hb] at ih ⊢ <;> omega

private theorem all_count (S : Finset Nat) (xs : List Nat) (h : ∀ a∈xs,a∈S) :
    num S xs = xs.length := by
  unfold num
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))]

private theorem no_inner (S : Finset Nat) (r : Row) (absent : ¬∃ a∈r.cities, a∈S) :
    inner S r.chosen = 0 := by
  unfold inner
  apply List.length_eq_zero.mpr
  apply List.filter_eq_nil_iff.mpr
  intro e he
  have u := (r.local_ends e (List.mem_append_left _ he)).1
  have no : e.1 ∉ S := fun h => absent ⟨_,u,h⟩
  simp [no]

def mixed (S : Finset Nat) (r : Row) :=
  if (∃ a∈r.cities,a∈S) ∧ (∃ a∈r.cities,a∉S) then 1 else 0
/-- The imbalance in units of selected incidences is at most three on
each mixed row, and zero on every other row. -/
theorem row_singles (S : Finset Nat) (r : Row) :
    2*inner S r.chosen ≤ num S (active r) + 3*mixed S r := by
  unfold mixed
  have chosen := active_inside S r.chosen
  have acts : num S (active r) = num S (r.chosen.map Prod.fst) + num S (r.other.map Prod.fst) := by
    simp [num,active,List.filter_append]
  have atMost : inner S r.chosen ≤ r.chosen.length := List.length_filter_le ..
  have cap := r.cap
  rw [acts]
  by_cases hit : ∃ a∈r.cities,a∈S
  · by_cases miss : ∃ a∈r.cities,a∉S
    · have cheaper := rim_strict S r.cities hit miss
      simp only [hit,miss,true_and,if_true]
      omega
    · have all (e : Edge) (he : e ∈ r.chosen ++ r.other) : e.1 ∈ S := by
        by_contra no
        exact miss ⟨e.1,(r.local_ends e he).1,no⟩
      have n1 := all_count S (r.chosen.map Prod.fst) (by
        intro a ha; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact all e (List.mem_append_left _ he))
      have n2 := all_count S (r.other.map Prod.fst) (by
        intro a ha; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact all e (List.mem_append_right _ he))
      simp only [List.length_map] at n1 n2
      have balanced := r.balanced
      simp only [miss,and_false,if_false]
      omega
  · rw [no_inner S r hit]
    simp only [hit,false_and,if_false]
    omega

/-- The two copies of the initial cover contribute enough slack to pay for
the rounded singles on every partially intersected row. -/
theorem row_cut (S : Finset Nat) (r : Row) :
    4*inner S (cycleEdges r.cities) + 2*inner S r.chosen + mixed S r ≤
      4*num S r.cities + num S (active r) := by
  have h := row_singles S r
  by_cases cutsRow : (∃ a∈r.cities,a∈S) ∧ (∃ a∈r.cities,a∉S)
  · have := rim_strict S r.cities cutsRow.1 cutsRow.2
    simp [mixed,cutsRow] at h ⊢
    omega
  · have := rim_bound S r.cities
    simp [mixed,cutsRow] at h ⊢
    omega

def cities (rs : List Row) := rs.flatMap Row.cities
def rims (rs : List Row) := rs.flatMap fun r => cycleEdges r.cities
def singles (rs : List Row) := rs.flatMap Row.chosen
def marks (rs : List Row) := rs.flatMap active

def splits (S : Finset Nat) (rs : List Row) := (rs.map (mixed S)).sum

private theorem inner_append (S : Finset Nat) (xs ys : List Edge) :
    inner S (xs++ys) = inner S xs + inner S ys := by simp [inner,List.filter_append]
private theorem num_append (S : Finset Nat) (xs ys : List Nat) :
    num S (xs++ys) = num S xs + num S ys := by simp [num,List.filter_append]

theorem rows_cut (S : Finset Nat) (rs : List Row) :
    4*inner S (rims rs) + 2*inner S (singles rs) + splits S rs ≤
    4*num S (cities rs) + num S (marks rs) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h := row_cut S r
    change 4*inner S (cycleEdges r.cities) + 2*inner S r.chosen + mixed S r ≤ _ at h
    change 4*inner S (cycleEdges r.cities ++ rims rs) + 2*inner S (r.chosen ++ singles rs) +
      (mixed S r + splits S rs) ≤ 4*num S (r.cities ++ cities rs) + num S (active r ++ marks rs)
    rw [inner_append,inner_append,num_append,num_append]
    omega

private theorem rim_cuts (S : Finset Nat) (rs : List Row) :
    inner S (rims rs) + splits S rs ≤ num S (cities rs) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h : inner S (cycleEdges r.cities) + mixed S r ≤ num S r.cities := by
      unfold mixed
      split
      · next h => have := rim_strict S r.cities h.1 h.2; omega
      · simpa using rim_bound S r.cities
    change inner S (cycleEdges r.cities ++ rims rs) + (mixed S r + splits S rs) ≤ num S (r.cities ++ cities rs)
    rw [inner_append,num_append]
    omega

private theorem singles_cut (S : Finset Nat) (rs : List Row) :
    2*inner S (singles rs) ≤ num S (marks rs) + 3*splits S rs := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have h := row_singles S r
    change 2*inner S (r.chosen ++ singles rs) ≤ num S (active r ++ marks rs) + 3*(mixed S r + splits S rs)
    rw [inner_append,num_append]
    omega

theorem endpoints_bound (S : Finset Nat) (es : List Edge) :
    2*inner S es ≤ num S (endpoints es) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    change 2*inner S (e::es) ≤ num S (e.1::e.2::endpoints es)
    rw [ncons,ncons]
    by_cases h : e.1∈S <;> by_cases k : e.2∈S <;> simp [inner,h,k] at ih ⊢ <;> omega

private theorem num_card (S : Finset Nat) (xs : List Nat) (nd : xs.Nodup) : num S xs ≤ S.card := by
  let ys := xs.filter (·∈S)
  have simple : ys.Nodup := nd.filter _
  change ys.length ≤ _
  rw [←List.toFinset_card_of_nodup simple]
  apply Finset.card_le_card
  intro a ha
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

/-- Only the city-degree equations and disjointness of cover cycles enter
the large-cut argument. Multiplicities are retained in all bags. -/
structure Source where
  rows : List Row
  whole : List Edge
  matching : List Edge
  disjoint : (cities rows).Nodup
  match_spans : (endpoints matching).Perm (cities rows)
  degree_two : (endpoints whole ++ marks rows).Perm (cities rows ++ cities rows)

def rounded (d : Source) := d.whole ++ singles d.rows
def aggregate (d : Source) (S : Finset Nat) :=
  2*inner S (rims d.rows) + 2*inner S d.matching + inner S (rounded d)

theorem doubled_bound (d : Source) (S : Finset Nat) :
    2*aggregate d S + splits S d.rows ≤ 8*S.card := by
  have h := rows_cut S d.rows
  have mc := endpoints_bound S d.matching
  have wc := endpoints_bound S d.whole
  have vertices := num_card S _ d.disjoint
  have matching := (d.match_spans.filter (·∈S)).length_eq
  change num S (endpoints d.matching) = num S (cities d.rows) at matching
  have deg := (d.degree_two.filter (·∈S)).length_eq
  change num S (endpoints d.whole ++ marks d.rows) = num S (cities d.rows ++ cities d.rows) at deg
  rw [num_append,num_append] at deg
  unfold aggregate rounded
  rw [inner_append]
  omega

theorem boundary_saving (d : Source) (S : Finset Nat) (k : Nat)
    (w : 2*inner S d.whole + k ≤ num S (endpoints d.whole)) :
    2*inner S (rounded d) + k ≤ 2*S.card + 3*splits S d.rows := by
  have h := singles_cut S d.rows
  have vertices := num_card S _ d.disjoint
  have deg := (d.degree_two.filter (·∈S)).length_eq
  change num S (endpoints d.whole ++ marks d.rows) = num S (cities d.rows ++ cities d.rows) at deg
  rw [num_append,num_append] at deg
  rw [rounded,inner_append]
  omega

theorem rounded_bound (d : Source) (S : Finset Nat) :
    2*inner S (rounded d) ≤ 2*S.card + 3*splits S d.rows :=
  boundary_saving d S 0 (endpoints_bound S d.whole)

theorem large_cut (d : Source) (S : Finset Nat) (large : 5 ≤ S.card) :
    aggregate d S ≤ 5*(S.card-1) := by have := doubled_bound d S; omega

/-- The two orientations of each edge in a simple undirected graph are
distinct and no orientation appears for two different edges. -/
def arcs (es : List Edge) := es.flatMap fun e => [e,e.swap]

def Simple (es : List Edge) : Prop :=
  (arcs es).Nodup ∧ ∀ e∈es, e.1 ≠ e.2

theorem simple_bound (S : Finset Nat) (es : List Edge) (simple : Simple es) :
    2*inner S es ≤ S.card*S.card-S.card := by
  let ys := (arcs es).filter (fun e => e.1∈S ∧ e.2∈S)
  have size : inner S (arcs es) = 2*inner S es := by
    clear simple ys
    induction es with
    | nil => rfl
    | cons e es ih =>
      change inner S ([e,e.swap] ++ arcs es) = _
      rw [inner_append,ih]
      by_cases h : e.1∈S <;> by_cases k : e.2∈S <;> simp [inner,h,k]
      all_goals omega
  change ys.length = 2*inner S es at size
  have ndup : ys.Nodup := simple.1.filter _
  rw [←size,←List.toFinset_card_of_nodup ndup,←Finset.offDiag_card]
  apply Finset.card_le_card
  intro b hb
  obtain ⟨mem,isin⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  have endpointsIn : b.1∈S ∧ b.2∈S := of_decide_eq_true isin
  obtain ⟨e,he,ori⟩ := List.mem_flatMap.mp mem
  have ne := simple.2 e he
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ori
  exact Finset.mem_offDiag.mpr ⟨endpointsIn.1,endpointsIn.2,by rcases ori with h|h <;> subst b; exact ne; exact Ne.symm ne⟩

private theorem occupancy (S : Finset Nat) (rs : List Row)
    (girth : ∀ r∈rs, 3 ≤ r.cities.length) (closed : splits S rs = 0) :
    num S (cities rs) = 0 ∨
    (∃ r∈rs, (∀ a∈r.cities, a∈S) ∧ r.cities.length = num S (cities rs)) ∨
    6 ≤ num S (cities rs) := by
  induction rs with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    change mixed S r + splits S rs = 0 at closed
    have rr : mixed S r=0 := by omega
    have tail := ih (fun i hi => girth i (List.mem_cons_of_mem _ hi)) (by omega)
    change num S (r.cities ++ cities rs) = 0 ∨ _ ∨ 6 ≤ num S (r.cities ++ cities rs)
    rw [show cities (r::rs)=r.cities++cities rs from rfl, num_append]
    by_cases hit : ∃ a∈r.cities,a∈S
    · have all (a : Nat) (ma : a∈r.cities) : a∈S := by
        by_contra no
        have miss : ∃ a∈r.cities,a∉S := ⟨_,ma,no⟩
        simp [mixed,hit,miss] at rr
      have n := all_count S r.cities all
      have len := girth r (by simp)
      rcases tail with z|⟨t,mt,_,st⟩|more
      · exact Or.inr (Or.inl ⟨r,by simp,all,by omega⟩)
      · have := girth t (List.mem_cons_of_mem _ mt); omega
      · omega
    · have empty : num S r.cities = 0 := by
        apply List.length_eq_zero.mpr
        apply List.filter_eq_nil_iff.mpr
        intro a ma
        simp [show a∉S from fun h => hit ⟨a,ma,h⟩]
      rw [empty,Nat.zero_add]
      rcases tail with z|⟨t,mt,atT,st⟩|more
      · exact Or.inl z
      · exact Or.inr (Or.inl ⟨t,List.mem_cons_of_mem _ mt,atT,st⟩)
      · exact Or.inr (Or.inr more)

/-- A tight cut of order at most five must be a complete cycle from the
original cover. This uses only disjointness and the minimum cycle length. -/
theorem tight_small (d : Source) (S : Finset Nat) (pos : 0 < S.card) (sm : S.card ≤ 5)
    (girth : ∀ r∈d.rows, 3 ≤ r.cities.length) (tight : inner S (rims d.rows) = S.card) :
    ∃ r∈d.rows, r.cities.toFinset = S ∧ r.cities.length=S.card := by
  have rcut := rim_cuts S d.rows
  have cap := num_card S _ d.disjoint
  obtain z|⟨r,hr,all,len⟩|many := occupancy S d.rows girth (by omega)
  · omega
  · have eqLen : r.cities.length=S.card := by omega
    have nd : r.cities.Nodup := (List.nodup_flatMap.mp d.disjoint).1 r hr
    refine ⟨r,hr,Finset.eq_of_subset_of_card_le ?_ ?_,eqLen⟩
    · intro a ha; exact all a (List.mem_toFinset.mp ha)
    · rw [List.toFinset_card_of_nodup nd,eqLen]
  · omega

/-- Two crossing whole-edge incidences are forced on a marked triangle or
square. These are precisely the lengths and internal matching counts that
trigger marking. -/
structure SmallConditions (d : Source) : Prop where
  girth : ∀ r∈d.rows, 3 ≤ r.cities.length
  simple : Simple (rounded d)
  marked : ∀ r∈d.rows,
    let S := r.cities.toFinset
    ((r.cities.length=3 ∧ inner S d.matching=1) ∨ (r.cities.length=4 ∧ inner S d.matching=2)) →
      2*inner S d.whole + 2 ≤ num S (endpoints d.whole)

theorem all_cuts (d : Source) (ok : SmallConditions d) (S : Finset Nat) (pos : 0 < S.card) :
    aggregate d S ≤ 5*(S.card-1) := by
  by_cases large : 5 ≤ S.card
  · exact large_cut d S large
  let s := S.card
  let c := inner S (rims d.rows)
  let m := inner S d.matching
  let r := inner S (rounded d)
  change 2*c+2*m+r ≤ 5*(s-1)
  have mc := endpoints_bound S d.matching
  have vertices := num_card S _ d.disjoint
  have matched := (d.match_spans.filter (·∈S)).length_eq
  change num S (endpoints d.matching) = num S (cities d.rows) at matched
  have mm : 2*m ≤ s := mc.trans (matched ▸ vertices)
  have cc := rim_cuts S d.rows
  change c + splits S d.rows ≤ _ at cc
  have cb : c ≤ s := by dsimp [s]; omega
  have simple := simple_bound S (rounded d) ok.simple
  change 2*r ≤ s*s-s at simple
  have cut := doubled_bound d S
  change 2*(2*c+2*m+r) + splits S d.rows ≤ 8*s at cut
  have can := rounded_bound d S
  change 2*r ≤ 2*s+3*splits S d.rows at can
  have small : s≤4 := by dsimp [s]; omega
  by_cases tight : c=s
  · obtain ⟨g,mg,eqS,len⟩ := tight_small d S pos (by omega) ok.girth tight
    have floor := ok.girth g mg
    have lb : 3≤s := by dsimp [s]; omega
    have close : splits S d.rows=0 := by dsimp [s] at tight; omega
    have pay : (s=3 ∧ m=1) ∨ (s=4 ∧ m=2) → r+1 ≤ s := by
      intro which
      have boundary := ok.marked g mg
      rw [eqS] at boundary
      have cash := boundary_saving d S 2 (boundary (by simpa only [len] using which))
      change 2*r+2 ≤ 2*s+3*splits S d.rows at cash
      omega
    rcases (show s=3 ∨ s=4 by omega) with size|size <;> rw [size] at simple ⊢ <;> simp only [Nat.reduceMul,Nat.reduceSub] at simple ⊢ <;> omega
  · rcases (show s=1 ∨ s=2 ∨ s=3 ∨ s=4 by dsimp [s] at *; omega) with size|size|size|size <;>
      rw [size] at simple ⊢ <;> simp only [Nat.reduceMul,Nat.reduceSub] at simple ⊢ <;> omega

end OrdinaryCutDensity
#print axioms OrdinaryCutDensity.row_cut
#print axioms OrdinaryCutDensity.doubled_bound
#print axioms OrdinaryCutDensity.large_cut
#print axioms OrdinaryCutDensity.tight_small
#print axioms OrdinaryCutDensity.all_cuts
