import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A replacement for the representative-matching step of DMPR Section 9.
Each kite owns at most two distinguished matching edges (an unused slot is
allowed). Merge its two edges only when it touches at most three cycles
and preserves distinct neighbors on every row with fewer than five edges.
Whether the later edge exchanges honor the resulting requests is separate. -/
namespace OrdinaryHallMatching
open Finset
open scoped BigOperators
variable {C K : Type} [Fintype C] [DecidableEq C] [DecidableEq K]

/-- Neighboring cycles of one distinguished edge. -/
def neighbors (raw : C → Finset (K × Bool)) (e : K × Bool) :=
  Finset.univ.filter (fun c => e ∈ raw c)

/-- The original rule merges the two resources whenever their union meets
at most three distinct cycles. -/
def sourceMerge (raw : C → Finset (K × Bool)) (k : K) : Bool :=
  decide (((neighbors raw (k,false)) ∪ (neighbors raw (k,true))).card ≤ 3)

/-- Long odd cycles can lose neighbors without dropping below degree three.
Only a row with fewer than five candidates can veto a merge. -/
def merge (raw : C → Finset (K × Bool)) (k : K) : Bool :=
  sourceMerge raw k && decide (∀ c, (raw c).card < 5 →
    (k,false) ∈ raw c → (k,true) ∉ raw c)

def key (combine : K → Bool) (e : K × Bool) :=
  (e.1, if combine e.1 then false else e.2)

omit [DecidableEq K] in
private theorem local_inj (combine : K → Bool) (row : Finset (K × Bool))
    (distinct : ∀ k, combine k = true → (k,false) ∈ row → (k,true) ∉ row) :
    Set.InjOn (key combine) (row : Set (K × Bool)) := by
  rintro ⟨i,a⟩ ha ⟨j,b⟩ hb h
  have eq : i=j := congrArg Prod.fst h
  subst j
  by_cases merged : combine i = true
  · cases a <;> cases b <;> first | rfl | exact False.elim (distinct _ merged ha hb) | exact False.elim (distinct _ merged hb ha)
  · simpa [key,merged] using h

/-- Each merged representative accounts for at most two original slots. -/
theorem two_slots (combine : K → Bool) (row : Finset (K × Bool)) :
    row.card ≤ 2*(row.image (key combine)).card := by
  let pack (e : K × Bool) := (key combine e,e.2)
  have inject : Function.Injective pack := by
    intro x y h
    exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z : (K × Bool) × Bool => z.2) h)
  have h := Finset.card_le_card_of_injOn (s:=row)
    (t := (row.image (key combine)).product (univ : Finset Bool)) pack
    (fun e he => mem_product.mpr ⟨mem_image_of_mem _ he, mem_univ _⟩) inject.injOn
  change row.card ≤ ((row.image (key combine)) ×ˢ (univ : Finset Bool)).card at h
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] at h
  exact h

theorem capacity (raw : C → Finset (K × Bool)) (combine : K → Bool)
    (bounded : ∀ k, combine k = true → sourceMerge raw k = true)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (e : K × Bool) :
    (univ.filter (fun c => e ∈ (raw c).image (key combine))).card ≤ 3 := by
  rcases e with ⟨k,b⟩
  by_cases merged : combine k = true
  · have limit : (neighbors raw (k,false) ∪ neighbors raw (k,true)).card ≤ 3 :=
      of_decide_eq_true (bounded k merged)
    apply le_trans (card_le_card ?_) limit
    intro c hc
    obtain ⟨⟨j,t⟩,ht,h⟩ := mem_image.mp (mem_filter.mp hc).2
    have eq : j=k := congrArg Prod.fst h
    subst j
    cases t <;> simp_all [neighbors]
  · apply le_trans (card_le_card ?_) ((cap (k,b)).trans (by decide : 2≤3))
    intro c hc
    obtain ⟨⟨j,t⟩,ht,h⟩ := mem_image.mp (mem_filter.mp hc).2
    have eq : j=k := congrArg Prod.fst h
    subst j
    simp [key,merged] at h
    simpa [neighbors,←h] using ht

omit [DecidableEq C] in
/-- Count the incidences in any family of rows in both directions. -/
private theorem sum_sizes {R : Type} [DecidableEq R] (row : C → Finset R)
    (upper : Nat)
    (cap : ∀ r, (univ.filter (fun c => r ∈ row c)).card ≤ upper) (s : Finset C) :
    ∑ c ∈ s, (row c).card ≤ (s.biUnion row).card * upper := by
  let t := s.biUnion row
  have hits (c : C) (hc : c ∈ s) : t.filter (fun r => r ∈ row c) = row c := by
    ext r
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hr => mem_biUnion.mpr ⟨c,hc,hr⟩
  have degree' : (∑ c ∈ s, (row c).card) = ∑ c ∈ s, ∑ r ∈ t, if r ∈ row c then 1 else 0 := by
    apply sum_congr rfl
    intro c hc
    rw [← Finset.sum_filter,hits c hc]
    simp
  rw [sum_comm] at degree'
  have limit (r : R) : (s.filter (fun c => r ∈ row c)).card ≤ upper :=
    (card_le_card (filter_subset_filter _ (subset_univ s))).trans (cap r)
  have bound : (∑ r ∈ t, ∑ c ∈ s, if r ∈ row c then 1 else 0) ≤ t.card * upper := by
    calc
      _ ≤ ∑ _r ∈ t, upper := by
        apply sum_le_sum
        intro r _
        simpa [← Finset.sum_filter] using limit r
      _ = _ := by simp
  exact degree'.le.trans bound

omit [DecidableEq C] in
theorem incidence_count {R : Type} [DecidableEq R] (row : C → Finset R)
    (lower upper : Nat) (degree : ∀ c, lower ≤ (row c).card)
    (cap : ∀ r, (univ.filter (fun c => r ∈ row c)).card ≤ upper) (s : Finset C) :
    s.card * lower ≤ (s.biUnion row).card * upper := by
  apply le_trans _ (sum_sizes row upper cap s)
  calc
    _ = ∑ _c ∈ s, lower := by simp
    _ ≤ _ := sum_le_sum (fun c _ => degree c)

omit [DecidableEq C] in
private theorem hall_three {R : Type} [DecidableEq R] (row : C → Finset R)
    (degree : ∀ c, 3 ≤ (row c).card)
    (cap : ∀ r, (univ.filter (fun c => r ∈ row c)).card ≤ 3) :
    ∃ assign : C → R, Function.Injective assign ∧ ∀ c, assign c ∈ row c := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' row).mp
  intro s
  have := incidence_count row 3 3 degree cap s
  omega

def Assigned (raw : C → Finset (K × Bool)) (combine : K → Bool) :=
  ∃ assign : C → K × Bool, Function.Injective assign ∧
    ∀ c, ∃ e ∈ raw c, key combine e = assign c

private theorem from_degrees (raw : C → Finset (K × Bool)) (combine : K → Bool)
    (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (bounded : ∀ k, combine k = true → sourceMerge raw k = true)
    (degree : ∀ c, 3 ≤ (raw c).card)
    (distinct : ∀ c, (raw c).card < 5 → ∀ k, combine k = true → (k,false) ∈ raw c → (k,true) ∉ raw c) :
    Assigned raw combine := by
  have enough (c : C) : 3 ≤ ((raw c).image (key combine)).card := by
    by_cases small : (raw c).card < 5
    · rw [card_image_of_injOn (local_inj combine (raw c) (distinct c small))]
      exact degree c
    · have := two_slots combine (raw c)
      omega
  obtain ⟨f,inj,hit⟩ := hall_three _ enough (capacity raw combine bounded cap)
  exact ⟨f,inj,fun c => mem_image.mp (hit c)⟩

/-- The modified merge leaves a matching covering every requesting cycle. -/
theorem representatives (raw : C → Finset (K × Bool))
    (degree : ∀ c, 3 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2) :
    Assigned raw (merge raw) :=
  from_degrees raw _ cap (fun _ yes => (Bool.and_eq_true_iff.mp yes).1) degree
    (fun c short _ yes => (of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2) c short)

/-- A failure of the original rule requires an eligible triangle touching
both distinguished edges of a single merged square. For odd cycles of
length at least five the original neighbor-count argument suffices. -/
theorem source_failure_requires_triangle (raw : C → Finset (K × Bool))
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (fails : ¬ Assigned raw (sourceMerge raw)) :
    ∃ c k, (raw c).card=3 ∧ sourceMerge raw k=true ∧ (k,false) ∈ raw c ∧ (k,true) ∈ raw c := by
  classical
  by_contra absent
  apply fails (from_degrees raw _ cap (fun _ h => h) (fun c => by have := size c; omega) ?_)
  intro c short k merged lo hi
  exact absent ⟨c,k,by have := size c; omega,merged,lo,hi⟩

/-- These are exactly the short rows that may lose the third neighbor.
The original square identifier is computed before removing any such rows. -/
def RepeatedAt (raw : C → Finset (K × Bool)) (c : C) (k : K) :=
  (raw c).card = 3 ∧ sourceMerge raw k = true ∧ (k,false) ∈ raw c ∧ (k,true) ∈ raw c

/-- All other rows can be assigned simultaneously using even the original
merges. Requests local to repeated triangles are the only ones set aside. -/
theorem ordinary_requests (raw : C → Finset (K × Bool))
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2) :
    ∃ assign : {c // ¬ ∃ k, RepeatedAt raw c k} → K × Bool, Function.Injective assign ∧
      ∀ c, ∃ e ∈ raw c.val, key (sourceMerge raw) e = assign c := by
  classical
  let Normal := {c // ¬ ∃ k, RepeatedAt raw c k}
  let row (c : C) := (raw c).image (key (sourceMerge raw))
  have enough (c : Normal) : 3 ≤ (row c.val).card := by
    rcases size c.val with small|long
    · change 3 ≤ ((raw c.val).image _).card
      rw [card_image_of_injOn (local_inj _ _ (by
        intro k merge left right
        exact c.property ⟨k,small,merge,left,right⟩)),small]
    · have h := two_slots (sourceMerge raw) (raw c.val)
      change 3 ≤ ((raw c.val).image _).card
      omega
  have cap' (r : K × Bool) : (univ.filter (fun c : Normal => r ∈ row c.val)).card ≤ 3 := by
    have h := capacity raw (sourceMerge raw) (fun _ x => x) cap r
    apply le_trans _ h
    apply card_le_card_of_injOn (fun c : Normal => c.val) _ Subtype.val_injective.injOn
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
  obtain ⟨f,inj,hit⟩ := hall_three (fun c : Normal => row c.val) enough cap'
  exact ⟨f,inj,fun c => mem_image.mp (hit c)⟩

/-- If two requesting triangles visit both edges of one square, no third
requesting cycle meets either edge. Each edge has only two endpoints. -/
theorem two_repetitions_exhaust (raw : C → Finset (K × Bool))
    (cap : ∀ e, (neighbors raw e).card ≤ 2) {k : K} {a b : C} (diff : a ≠ b)
    (first : RepeatedAt raw a k) (second : RepeatedAt raw b k) {c : C} {s : Bool}
    (touches : (k,s) ∈ raw c) : c=a ∨ c=b := by
  classical
  by_contra miss
  have ha : a ∈ neighbors raw (k,s) := mem_filter.mpr ⟨mem_univ _,by cases s; exact first.2.2.1; exact first.2.2.2⟩
  have hb : b ∈ neighbors raw (k,s) := mem_filter.mpr ⟨mem_univ _,by cases s; exact second.2.2.1; exact second.2.2.2⟩
  have hc : c ∈ neighbors raw (k,s) := mem_filter.mpr ⟨mem_univ _,touches⟩
  have subset : ({a,b,c} : Finset C) ⊆ neighbors raw (k,s) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  have lo := card_le_card subset
  have ac : a ≠ c := fun eq => miss (Or.inl eq.symm)
  have bc : b ≠ c := fun eq => miss (Or.inr eq.symm)
  simp [diff,ac,bc] at lo
  have := cap (k,s)
  omega

omit [Fintype C] [DecidableEq C] in
private theorem image_union (raw : C → Finset (K × Bool)) (combine : K → Bool) (s : Finset C) :
    (s.biUnion raw).image (key combine) = s.biUnion (fun c => (raw c).image (key combine)) := by
  ext x
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨e,⟨c,hc,he⟩,eq⟩; exact ⟨c,hc,e,he,eq⟩
  · rintro ⟨c,hc,e,he,eq⟩; exact ⟨e,⟨c,hc,he⟩,eq⟩

omit [DecidableEq C] in
/-- A Hall deficiency of d requires at least 4d requesting cycles. Each
neighbor represents at most two physical edges, each incident to at most
two cycles; each cycle sees at least three distinct physical edges. -/
theorem deficiency_size (raw : C → Finset (K × Bool)) (combine : K → Bool)
    (degree : ∀ c, 3 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (s : Finset C) :
    4 * (s.card - (s.biUnion (fun c => (raw c).image (key combine))).card) ≤ s.card := by
  have seen := incidence_count raw 3 2 degree cap s
  have slots := two_slots combine (s.biUnion raw)
  rw [image_union] at slots
  omega

omit [DecidableEq C] in
theorem failed_family (raw : C → Finset (K × Bool)) (combine : K → Bool)
    (failure : ¬ Assigned raw combine) :
    ∃ s : Finset C, (s.biUnion (fun c => (raw c).image (key combine))).card < s.card := by
  classical
  have bad : ¬ ∀ s : Finset C, s.card ≤ (s.biUnion (fun c => (raw c).image (key combine))).card := by
    intro all
    obtain ⟨f,inj,hit⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp all
    exact failure ⟨f,inj,fun c => mem_image.mp (hit c)⟩
  push_neg at bad
  exact bad

omit [DecidableEq C] in
/-- Sharp city lower bound for failure of this matching step. Distinct
eligible cycles are vertex-disjoint. The twelve-city fixture attains it. -/
theorem failure_needs_twelve {V : Type} [Fintype V] [DecidableEq V]
    (raw : C → Finset (K × Bool)) (combine : K → Bool) (cities : C → Finset V)
    (degree : ∀ c, 3 ≤ (raw c).card) (cap : ∀ e, (neighbors raw e).card ≤ 2)
    (lengths : ∀ c, 3 ≤ (cities c).card)
    (disjoint : ∀ v, (univ.filter (fun c => v ∈ cities c)).card ≤ 1)
    (failure : ¬ Assigned raw combine) : 12 ≤ Fintype.card V := by
  classical
  obtain ⟨s,short⟩ := failed_family raw combine failure
  have size := deficiency_size raw combine degree cap s
  have count := incidence_count cities 3 1 lengths disjoint s
  have bound := card_le_univ (s.biUnion cities)
  omega

/-- At the sharp city count the deficient family comprises all the
requesting cycles. These are four triangles spanning the twelve cities.
Across them all six physical matching edges are compressed into three
square resources. -/
theorem twelve_profile {V : Type} [Fintype V] [DecidableEq V]
    (raw : C → Finset (K × Bool)) (combine : K → Bool) (cities : C → Finset V)
    (twelve : Fintype.card V = 12) (degree : ∀ c, 3 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (lengths : ∀ c, 3 ≤ (cities c).card)
    (disjoint : ∀ v, (univ.filter (fun c => v ∈ cities c)).card ≤ 1) (failure : ¬ Assigned raw combine) :
    Fintype.card C = 4 ∧ univ.biUnion cities = univ ∧ (∀ c, (cities c).card = 3) ∧
    (univ.biUnion raw).card = 6 ∧ ((univ.biUnion raw).image (key combine)).card = 3 ∧
    (∀ e ∈ univ.biUnion raw, combine e.1 = true) := by
  classical
  obtain ⟨s,short⟩ := failed_family raw combine failure
  have large := deficiency_size raw combine degree cap s
  have upper := incidence_count cities 3 1 lengths disjoint univ
  have vs := card_le_univ (univ.biUnion cities)
  have sc := card_le_univ s
  rw [card_univ] at upper
  have size : Fintype.card C = 4 := by omega
  have full : s = univ := eq_univ_of_card _ (by omega)
  subst s
  rw [card_univ,←image_union] at short large
  let xs := univ.biUnion raw
  let keys := xs.image (key combine)
  have seen := incidence_count raw 3 2 degree cap univ
  rw [card_univ] at seen
  have slots := two_slots combine xs
  change xs.card ≤ 2*keys.card at slots
  change Fintype.card C * 3 ≤ xs.card * 2 at seen
  change keys.card < Fintype.card C at short
  have nx : xs.card = 6 := by omega
  have nk : keys.card = 3 := by omega
  refine ⟨size,eq_univ_of_card _ (by omega),?_,nx,nk,?_⟩
  · intro c
    have mass := sum_sizes cities 1 disjoint univ
    have erase := (univ : Finset C).sum_erase_add (fun x => (cities x).card) (mem_univ c)
    change (∑ j ∈ univ.erase c, (cities j).card) + (cities c).card = ∑ j : C, (cities j).card at erase
    have rest : (univ.erase c).card * 3 ≤ ∑ j ∈ univ.erase c, (cities j).card := by
      calc
        _ = ∑ _j ∈ univ.erase c, 3 := by simp
        _ ≤ _ := sum_le_sum (fun j _ => lengths j)
    rw [card_erase_of_mem (mem_univ c),card_univ] at rest
    have := lengths c
    omega
  · intro e he
    let pack (x : K × Bool) := (key combine x,x.2)
    have inj : Function.Injective pack := fun x y h => Prod.ext
      (congrArg (fun z : (K × Bool) × Bool => z.1.1) h) (congrArg (fun z : (K × Bool) × Bool => z.2) h)
    have subset : xs.image pack ⊆ keys ×ˢ (univ : Finset Bool) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have eq := eq_of_subset_of_card_le subset (by
      rw [card_product,card_univ,Fintype.card_bool,card_image_of_injective xs inj,nk,nx])
    have has : (key combine e,!e.2) ∈ xs.image pack := by
      rw [eq]
      exact mem_product.mpr ⟨mem_image_of_mem _ he,mem_univ _⟩
    obtain ⟨x,_,pair⟩ := mem_image.mp has
    have block : x.1 = e.1 := congrArg (fun z : (K × Bool) × Bool => z.1.1) pair
    have side : (key combine x).2 = (key combine e).2 := congrArg (fun z : (K × Bool) × Bool => z.1.2) pair
    have flip : x.2 = !e.2 := congrArg (fun z : (K × Bool) × Bool => z.2) pair
    by_contra absent
    simp [key,block,absent] at side
    cases t : e.2 <;> simp [t] at flip side <;> simp_all

end OrdinaryHallMatching
#print axioms OrdinaryHallMatching.representatives
#print axioms OrdinaryHallMatching.source_failure_requires_triangle
#print axioms OrdinaryHallMatching.ordinary_requests
#print axioms OrdinaryHallMatching.two_repetitions_exhaust
#print axioms OrdinaryHallMatching.deficiency_size
#print axioms OrdinaryHallMatching.failure_needs_twelve
#print axioms OrdinaryHallMatching.twelve_profile
