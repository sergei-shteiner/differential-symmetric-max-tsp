import OrdinaryHallCoordinated
import OrdinaryRequestedSquares

/-! Local implementation of simultaneous Hall requests on saturated squares.
A slot is a physical distinguished matching edge. Its two endpoint cities
are indexed by booleans. A closed whole triangle meeting both slots has
one exterior city. Reversing this triangle interchanges its two possible
outgoing ports at the square. No change of other cycle orientations is
needed to choose the prescribed outgoing port. -/
namespace OrdinaryHallCoordinatedExchange
open OrdinaryHallCoordinated OrdinaryHallMatching OrdinaryHallDeficit
open OrdinaryRequestedSquares OrdinaryColors Finset
variable {C K : Type} [Fintype C] [DecidableEq C] [DecidableEq K]

/-- At every eligible extra square each of the four physical cities lies on
a requesting whole cycle. Both ends of the same slot lie on distinct cycles. -/
theorem occupied (raw : Raw C K) {c : C} {k : K} (ex : Exceptional raw c k)
    (city : Bool → Bool → Nat) (cycle : C → Finset Nat)
    (reads : ∀ a s, (k,s)∈raw a ↔ ∃ z, city s z ∈ cycle a)
    (disjoint : ∀ a b, a≠b → Disjoint (cycle a) (cycle b)) (s : Bool) :
    ∃ a b, a≠b ∧ city s false ∈ cycle a ∧ city s true ∈ cycle b := by
  have large : 1<(neighbors raw (k,s)).card := by rw [ex.2 s]; decide
  obtain ⟨a,ma,b,mb,diff⟩ := one_lt_card.mp large
  obtain ⟨u,hu⟩ := (reads a s).mp (mem_filter.mp ma).2
  obtain ⟨v,hv⟩ := (reads b s).mp (mem_filter.mp mb).2
  have ne : u≠v := fun eq => Finset.disjoint_left.mp (disjoint a b diff) hu (eq ▸ hv)
  cases u <;> cases v
  · exact False.elim (ne rfl)
  · exact ⟨a,b,diff,hu,hv⟩
  · exact ⟨b,a,diff.symm,hv,hu⟩
  · exact False.elim (ne rfl)

/-- The base contains each rounded whole edge at most once. Every edge
comes from an incidence in the relaxed factor. On a closed whole cycle
the two incident factor ports are occupied by its own edges. -/
structure Source (raw : Raw C K) (k : K) where
  city : Bool → Bool → Nat
  unique : Function.Injective (Function.uncurry city)
  cycle : C → Finset Nat
  reads : ∀ a s, (k,s)∈raw a ↔ ∃ z, city s z ∈ cycle a
  disjoint : ∀ a b, a≠b → Disjoint (cycle a) (cycle b)
  inc : Nat → Finset Nat
  closed : ∀ a, Closed inc (cycle a)
  matching : Finset Edge
  base : Finset Edge
  fromPort : ∀ u v, edge u v∈base → v∈inc u ∨ u∈inc v
  partner : ∀ s j v, edge (city s j) v∈matching ↔ v=city s (!j)

namespace Source
variable {raw : Raw C K} {k : K} (D : Source raw k)
def slot (s : Bool) := edge (D.city s false) (D.city s true)

theorem slot_edges {c : C} (ex : Exceptional raw c k) (s : Bool) :
    D.slot s ∈ D.matching ∧ D.slot s ∉ D.base := by
  obtain ⟨a,b,ab,ha,hb⟩ := occupied raw ex D.city D.cycle D.reads D.disjoint s
  exact ⟨(D.partner s false _).mpr rfl,
    no_rounded_crossing D.inc D.base D.fromPort (D.closed a) (D.closed b) (D.disjoint a b ab) ha hb⟩

private theorem eq_edge (a b c d : Nat) : edge a b=edge c d ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by simp only [edge,Prod.mk.injEq]; omega

omit [Fintype C] [DecidableEq C] [DecidableEq K] in
private theorem city_inj {s t u v : Bool} (h : D.city s u = D.city t v) : (s,u)=(t,v) :=
  D.unique (show Function.uncurry D.city (s,u) = Function.uncurry D.city (t,v) from h)

omit [Fintype C] [DecidableEq C] [DecidableEq K] in
private theorem slot_inj : Function.Injective D.slot := by
  intro s t eq
  rcases (eq_edge ..).mp eq with ⟨a,_⟩|⟨a,_⟩ <;> exact congrArg Prod.fst (D.city_inj a)

private theorem multiplicity (M B : Finset Edge) (cut side e : Edge) :
    (after M B cut side).count e =
    (if e∈M then 1 else 0) + (if e≠cut ∧ e∈B then 1 else 0) + (if e=side then 1 else 0) := by
  rw [after,Multiset.count_add,Multiset.count_add,Multiset.count_eq_of_nodup M.nodup,
    Multiset.count_eq_of_nodup (B.erase cut).nodup,Multiset.count_singleton]
  simp only [Finset.mem_val,Finset.mem_erase]

/-- A whole requesting triangle touches both slots. Its third city is
outside the square and both crossing edges are original whole edges. -/
structure Triangle (c : C) where
  corner : Bool → Bool
  outside : Nat
  externalCity : ∀ s v, outside ≠ D.city s v
  cities : D.cycle c = {D.city false (corner false),D.city true (corner true),outside}
  inner : edge (D.city false (corner false)) (D.city true (corner true)) ∈ D.base
  crosses : ∀ s, edge (D.city s (corner s)) outside ∈ D.base

/-- Physical input tying a three-slot row to the vertices and edges of its
original whole triangle. Saturation and disjointness force the third city
outside the square. All three of its physical edges are retained in the proof. -/
theorem triangle_of_row {c : C} (ex : Exceptional raw c k)
    (len : (D.cycle c).card=3)
    (whole : ∀ a∈D.cycle c, ∀ b∈D.cycle c, a≠b → edge a b∈D.base) :
    Nonempty (D.Triangle c) := by
  classical
  have hits (s : Bool) : ∃ v, D.city s v∈D.cycle c := (D.reads c s).mp (by
    cases s; exact ex.1.2.2.1; exact ex.1.2.2.2)
  choose q hq using hits
  have dis (s : Bool) : D.city s (!q s) ∉ D.cycle c := by
    obtain ⟨a,b,ab,ha,hb⟩ := occupied raw ex D.city D.cycle D.reads D.disjoint s
    have same {a b : C} {v : Nat} (ha : v∈D.cycle a) (hb : v∈D.cycle b) : a=b := by
      by_contra diff; exact disjoint_left.mp (D.disjoint a b diff) ha hb
    intro h
    have yes := hq s
    cases bit : q s <;> rw [bit] at yes h <;> simp only [Bool.not_false,Bool.not_true] at h
    · exact ab ((same ha yes).trans (same hb h).symm)
    · exact ab ((same ha h).trans (same hb yes).symm)
  let a := D.city false (q false)
  let b := D.city true (q true)
  have diff : a≠b := by
    intro eq
    have no := congrArg Prod.fst (D.city_inj eq)
    contradiction
  have outside : ∃ y∈D.cycle c, y≠a ∧ y≠b := by
    by_contra! h
    have sub : D.cycle c ⊆ {a,b} := by
      intro y hy
      by_cases eq : y=a
      · simp [eq]
      · simp [h y hy eq]
    have bound := card_le_card sub
    simp [len,diff] at bound
  obtain ⟨y,hy,ya,yb⟩ := outside
  have out (s v : Bool) : y ≠ D.city s v := by
    intro eq
    by_cases bit : v=q s
    · rw [bit] at eq
      cases s; exact ya eq; exact yb eq
    · have opp : v=(!q s) := by cases v <;> cases h : q s <;> simp_all
      exact dis s (opp ▸ eq ▸ hy)
  have sub : ({a,b,y} : Finset Nat) ⊆ D.cycle c := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hq false
    · exact hq true
    · exact hy
  have eq := eq_of_subset_of_card_le sub (by simp [len,diff,Ne.symm ya,Ne.symm yb])
  exact ⟨⟨q,y,out,eq.symm,whole _ (hq false) _ (hq true) diff,
    fun s => whole _ (hq s) _ hy (Ne.symm (out s _))⟩⟩

namespace Triangle
variable {D} {c : C} (T : D.Triangle c)
def tail (b : Bool) := D.city b (T.corner b)
def cut (b : Bool) := edge (T.tail b) T.outside

/-- This cyclic orientation enters the square at the other slot and
leaves it by the crossing edge at slot b. -/
def orientation (b : Bool) : List (Nat×Nat) :=
  [(T.outside,T.tail (!b)),(T.tail (!b),T.tail b),(T.tail b,T.outside)]

omit [Fintype C] [DecidableEq C] [DecidableEq K] in
theorem reversed : (T.orientation true).Perm ((T.orientation false).map Prod.swap) := by
  simp only [orientation,List.map_cons,List.map_nil,Prod.swap_prod_mk,Bool.not_false,Bool.not_true]
  exact List.reverse_perm [_ , _, _]

omit [Fintype C] [DecidableEq C] [DecidableEq K] in
theorem directed_cut (b : Bool) : (T.tail b,T.outside)∈T.orientation b := by simp [orientation]
end Triangle

/-- The selected matching edge is the only doubled matching edge at the
square. Its owner's oriented triangle is actually cut. Every edge incident
to either city of the opposite slot has at most one copy. -/
theorem serve {c : C} (ex : Exceptional raw c k) (T : D.Triangle c) (b : Bool) :
    let A := after D.matching D.base (T.cut b) (D.slot b)
    (T.tail b,T.outside)∈T.orientation b ∧ T.cut b∈D.base ∧ A.count (T.cut b)=0 ∧
    (∀ s, A.count (D.slot s) = if s=b then 2 else 1) ∧
    ∀ j v, A.count (edge (D.city (!b) j) v) ≤ 1 := by
  dsimp only
  have out := T.crosses b
  have notM : T.cut b ∉ D.matching := fun h =>
    T.externalCity _ _ ((D.partner b (T.corner b) T.outside).mp h)
  have cutNe : T.cut b ≠ D.slot b := fun h =>
    notM (h ▸ (D.slot_edges ex b).1)
  refine ⟨T.directed_cut b,out,by simp [multiplicity,notM,cutNe],?_,?_⟩
  · intro s
    obtain ⟨yes,no⟩ := D.slot_edges ex s
    have same : D.slot s=D.slot b ↔ s=b := D.slot_inj.eq_iff
    rw [multiplicity]
    simp only [yes,no,and_false,if_false,if_true,same,Nat.add_zero]
    split <;> decide
  · intro j v
    have away : edge (D.city (!b) j) v ≠ D.slot b := by
      intro clash
      rcases (eq_edge ..).mp clash with ⟨a,_⟩|⟨a,_⟩ <;>
        have impossible := congrArg Prod.fst (D.city_inj a) <;> cases b <;> contradiction
    rw [multiplicity]
    by_cases h : edge (D.city (!b) j) v ∈ D.matching
    · have value := (D.partner (!b) j v).mp h
      have z : edge (D.city (!b) j) v = D.slot (!b) := by
        rw [value]; cases j <;> simp [slot,edge,min_comm,max_comm]
      have absent := D.slot_edges ex (!b)
      have diff : D.slot (!b) ≠ D.slot b := z ▸ away
      simp [z,absent.1,absent.2,diff]
    · simp [away,h]; split <;> decide

/-- Physical whole edges internal to the four-city square. -/
def internalEdges : Finset Edge :=
  (((Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).filter
    (fun x => x.1 ≠ x.2)).image (fun x =>
      edge (D.city x.1.1 x.1.2) (D.city x.2.1 x.2.2))).filter (· ∈ D.base)

private theorem pair_order (g : Bool → Nat) (s t : Bool) (diff : s≠t) :
    edge (g s) (g t) = edge (g false) (g true) := by
  cases s <;> cases t <;> simp_all [edge,min_comm,max_comm]

/-- Every internal edge is either the repeated triangle's side (or
diagonal) or the unique possible edge between the other two cities.
There can therefore be only two or three outgoing exterior incidences in
a balanced orientation of the whole relaxed edges with degree two. -/
theorem geometry {c : C} (ex : Exceptional raw c k) (T : D.Triangle c)
    (outgoing : ℕ) (incidences : 2*outgoing + 2*D.internalEdges.card=8) :
    (D.internalEdges.card=1 ∧ outgoing=3) ∨ (D.internalEdges.card=2 ∧ outgoing=2) := by
  classical
  let r (s) := D.city s (!T.corner s)
  have different (s) : r s ∉ D.cycle c := by
    intro h
    rw [T.cities] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with a|a|a
    · have eq := D.city_inj a
      obtain rfl : s=false := congrArg Prod.fst eq
      have impossible := congrArg Prod.snd eq
      cases w : T.corner false <;> simp_all
    · have eq := D.city_inj a
      obtain rfl : s=true := congrArg Prod.fst eq
      have impossible := congrArg Prod.snd eq
      cases w : T.corner true <;> simp_all
    · exact T.externalCity _ _ a.symm
  have separate (s t : Bool) : edge (T.tail s) (r t) ∉ D.base := by
    obtain ⟨a,b,_,ha,hb⟩ := occupied raw ex D.city D.cycle D.reads D.disjoint t
    have rr : ∃ d, r t∈D.cycle d := by
      cases h : T.corner t
      · exact ⟨b,by simpa [r,h] using hb⟩
      · exact ⟨a,by simpa [r,h] using ha⟩
    obtain ⟨d,hd⟩ := rr
    have cd : c≠d := fun eq => different t (eq ▸ hd)
    apply no_rounded_crossing D.inc D.base D.fromPort (D.closed c) (D.closed d) (D.disjoint _ _ cd) _ hd
    rw [T.cities]; cases s <;> simp [Triangle.tail]
  let X := edge (T.tail false) (T.tail true)
  let Y := edge (r false) (r true)
  have within : D.internalEdges ⊆ {X,Y} := by
    intro e he
    obtain ⟨out,inside⟩ := mem_filter.mp he
    obtain ⟨⟨⟨s,u⟩,⟨t,v⟩⟩,mem,rfl⟩ := mem_image.mp out
    have diff : (s,u) ≠ (t,v) := (mem_filter.mp mem).2
    change edge (D.city s u) (D.city t v) ∈ D.base at inside
    change edge (D.city s u) (D.city t v) ∈ {X,Y}
    have flipLocal (b d : Bool) (h : b≠d) : b=(!d) := by cases b <;> cases d <;> simp_all
    by_cases su : u=T.corner s <;> by_cases tv : v=T.corner t
    · subst u; subst v
      have st : s≠t := by rintro rfl; exact diff rfl
      exact mem_insert.mpr (Or.inl (pair_order T.tail s t st))
    · have vv := flipLocal v (T.corner t) tv
      rw [su,vv] at inside
      exact False.elim (separate s t inside)
    · have uu := flipLocal u (T.corner s) su
      rw [uu,tv] at inside
      have flip : edge (r s) (T.tail t) = edge (T.tail t) (r s) := by simp [edge,min_comm,max_comm]
      exact False.elim (separate t s (flip ▸ inside))
    · have uu := flipLocal u (T.corner s) su
      have vv := flipLocal v (T.corner t) tv
      have st : s≠t := by rintro rfl; exact diff (Prod.ext rfl (uu.trans vv.symm))
      rw [uu,vv]
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (pair_order r s t st)))
  have count := card_le_card within
  have atMost : ({X,Y} : Finset Edge).card ≤ 2 := by by_cases h : X=Y <;> simp [h]
  have present : X ∈ D.internalEdges := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨((false,T.corner false),(true,T.corner true)),
      mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩,T.inner⟩
    simp
  have pos : 0 < D.internalEdges.card := card_pos.mpr ⟨_,present⟩
  omega

/-- All other exchanges may remove arbitrary additional base edges. Their
added rims lie in other vertex-disjoint kites. This gives exactly the local
multiplicities in the final simultaneous exchange. -/
theorem served_after_all {c : C} (ex : Exceptional raw c k) (T : D.Triangle c) (b : Bool)
    (cuts added : Finset Edge) (removed : T.cut b∈cuts)
    (localAdd : ∀ s j v, edge (D.city s j) v∈added ↔ edge (D.city s j) v=D.slot b) :
    let G := D.matching.val + (D.base \ cuts).val + added.val
    G.count (T.cut b)=0 ∧ G.count (D.slot b)=2 ∧ G.count (D.slot (!b))=1 ∧
      ∀ j v, G.count (edge (D.city (!b) j) v) ≤ 1 := by
  dsimp only
  let G := D.matching.val + (D.base \ cuts).val + added.val
  let A := after D.matching D.base (T.cut b) (D.slot b)
  have formula (s j v) :
      G.count (edge (D.city s j) v) = (if edge (D.city s j) v∈D.matching then 1 else 0) +
      (if edge (D.city s j) v∈D.base ∧ edge (D.city s j) v∉cuts then 1 else 0) +
      (if edge (D.city s j) v=D.slot b then 1 else 0) := by
    simp only [G,Multiset.count_add,Multiset.count_eq_of_nodup D.matching.nodup,
      Multiset.count_eq_of_nodup (D.base \ cuts).nodup,Multiset.count_eq_of_nodup added.nodup,
      Finset.mem_val,mem_sdiff,localAdd]
  have monotone (s j v) : G.count (edge (D.city s j) v) ≤ A.count (edge (D.city s j) v) := by
    rw [formula,multiplicity]
    split_ifs <;> simp_all
  obtain ⟨_,_,clear,_,safe⟩ := D.serve ex T b
  have count (s : Bool) : G.count (D.slot s) = if s=b then 2 else 1 := by
    obtain ⟨yes,no⟩ := D.slot_edges ex s
    rw [show G.count (D.slot s)=_ from formula s false (D.city s true)]
    change (if D.slot s ∈ D.matching then 1 else 0) + (if D.slot s ∈ D.base ∧ D.slot s ∉ cuts then 1 else 0) +
      (if D.slot s=D.slot b then 1 else 0) = _
    simp only [yes,no,true_and,false_and,if_false,if_true,Nat.add_zero,D.slot_inj.eq_iff]
    split <;> decide
  refine ⟨Nat.eq_zero_of_le_zero ((monotone b (T.corner b) T.outside).trans clear.le),
    by change G.count (D.slot b)=2; simp only [count,if_true],
    by change G.count (D.slot (!b))=1; rw [count]; cases b <;> decide,fun j v => (monotone (!b) j v).trans (safe j v)⟩

end Source
/-- A single reversal bit per whole triangle implements all simultaneous
two-request choices: its preferred outgoing slot in the initial orientation
is allowed to differ from one square to another. At every doubled original
key the caller may supply the local incidence readout and the edges of
the original whole triangle. Both the transferred and untouched slot are
certified in the resulting physical multiset. -/
theorem coordinated (raw : Raw C K)
    (size : ∀ c, (raw c).card = 3 ∨ 5 ≤ (raw c).card)
    (cap : ∀ e, (neighbors raw e).card ≤ 2) (forward : C → K → Bool) :
    ∃ (p : C → K × Bool) (reverse : C → Bool) (pivot : K → Option C),
      Function.Injective p ∧ (∀ c, p c∈raw c) ∧
      ∀ a b, a≠b → key (sourceMerge raw) (p a)=key (sourceMerge raw) (p b) →
        let k := (p a).1
        ∃ c, pivot k=some c ∧ (p c).1=k ∧ Exceptional raw c k ∧
          ∀ D : Source raw k, (D.cycle c).card=3 →
            (∀ u∈D.cycle c, ∀ v∈D.cycle c, u≠v → edge u v∈D.base) →
            ∃ T : D.Triangle c,
              let s := xor (forward c k) (reverse c)
              let A := after D.matching D.base (T.cut s) (D.slot s)
              s=(p c).2 ∧ (T.tail s,T.outside)∈T.orientation s ∧ T.cut s∈D.base ∧
              A.count (T.cut s)=0 ∧ A.count (D.slot s)=2 ∧
              ∀ d, d≠c → (p d).1=k → A.count (D.slot (p d).2)=1 ∧
                ∀ j v, A.count (edge (D.city (p d).2 j) v) ≤ 1 := by
  classical
  obtain ⟨schedules,_,unique,mem,_,collide⟩ := representatives raw size cap
  let p := schedules 0
  let rev (c) := xor (forward c (p c).1) (p c).2
  let useful (k : K) (c : C) := (p c).1=k ∧ Exceptional raw c k
  let pivot (k : K) := if h : ∃ c, useful k c then some h.choose else none
  refine ⟨p,rev,pivot,unique 0,mem 0,?_⟩
  intro a b diff same
  dsimp only
  let k := (p a).1
  have sites := congrArg Prod.fst same
  change (p a).1=(p b).1 at sites
  have hit : ∃ c, useful k c := by
    rcases (collide 0 a b diff same).2 with h|h
    · exact ⟨a,rfl,h⟩
    · exact ⟨b,sites.symm,h⟩
  let c := hit.choose
  obtain ⟨pc,ex⟩ := hit.choose_spec
  refine ⟨c,by simp [pivot,hit,c,k],pc,ex,?_⟩
  intro D len whole
  obtain ⟨T⟩ := D.triangle_of_row ex len whole
  have direction : xor (forward c k) (rev c) = (p c).2 := by
    change xor (forward c k) (xor (forward c (p c).1) (p c).2) = (p c).2
    rw [pc]; cases forward c k <;> cases (p c).2 <;> rfl
  refine ⟨T,?_⟩
  dsimp only
  change _ ∧ _
  rw [direction]
  obtain ⟨arc,edgeIn,cut,count,clean⟩ := D.serve ex T (p c).2
  refine ⟨rfl,arc,edgeIn,cut,by simp [count],?_⟩
  intro d dc pd
  have other : (p d).2≠(p c).2 := fun eq => dc (unique 0 (Prod.ext (pd.trans pc.symm) eq))
  have opp : (p d).2= !(p c).2 := by
    cases h : (p d).2 <;> cases g : (p c).2 <;> simp_all
  exact ⟨by simp [count,other],opp ▸ clean⟩

end OrdinaryHallCoordinatedExchange
#print axioms OrdinaryHallCoordinatedExchange.occupied
#print axioms OrdinaryHallCoordinatedExchange.Source.serve
#print axioms OrdinaryHallCoordinatedExchange.Source.triangle_of_row
#print axioms OrdinaryHallCoordinatedExchange.coordinated
#print axioms OrdinaryHallCoordinatedExchange.Source.geometry
#print axioms OrdinaryHallCoordinatedExchange.Source.served_after_all
