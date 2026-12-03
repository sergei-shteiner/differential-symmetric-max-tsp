import OrdinarySourceTightQuotient
import OrdinarySourceTightBoundary
import OrdinaryTightRainbowGlue

/-! Proper external colors on any disjoint family of tight triangles
and squares. The two matching copies use separate fixed colors.
The rounded edges have quotient degree at most two, and a greedy scan
of their actual copies uses the remaining three colors. -/
namespace OrdinaryTightRainbowExternal
open OrdinaryFactor OrdinaryInitialOptimization OrdinaryInitialPipeline OrdinaryRelaxedCover
  OrdinarySourceTightSets OrdinarySourceOrientation OrdinarySourceTightQuotient
  OrdinarySourceForestDensity OrdinaryCutDensity OrdinaryFiveSimpleSource OrdinaryColors TourAlgorithm Finset
variable {n : Nat}
set_option maxHeartbeats 1500000

def touch (A : Finset (Fin n)) (e : Edge) := e.1∈labels A ∨ e.2∈labels A
instance (A : Finset (Fin n)) (e : Edge) : Decidable (touch A e) := by unfold touch; infer_instance

def degree (A : Finset (Fin n)) (es : List Edge) := (es.filter (fun e => decide (touch A e))).length
def links {k} (tagged : List (Fin k × Edge)) (t : Fin k) := (tagged.filter (fun p => decide (p.1=t))).map Prod.snd

def clash (B : Family n) (e t : Edge) := ∃A∈B,touch A e ∧ touch A t
instance (B : Family n) (e t : Edge) : Decidable (clash B e t) := by unfold clash; infer_instance

def blocked (B : Family n) (e : Edge) (ts : List (Fin 3 × Edge)) :=
  (ts.filter (fun t => decide (clash B e t.2))).map Prod.fst

private def fresh (used : List (Fin 3)) : Fin 3 :=
  if 0∉used then 0 else if 1∉used then 1 else 2

def three (B : Family n) : List Edge → List (Fin 3 × Edge)
  | [] => []
  | e::es => let ts := three B es; (fresh (blocked B e ts),e)::ts

private theorem avail (used : List (Fin 3)) (small : used.length≤2) : fresh used∉used := by
  by_cases a : (0 : Fin 3)∈used
  · by_cases b : (1 : Fin 3)∈used
    · simp [fresh,a,b]; intro c
      have sub : (univ : Finset (Fin 3)) ⊆ used.toFinset := by
        intro v _; apply List.mem_toFinset.mpr; fin_cases v <;> assumption
      have cap := (card_le_card sub).trans (List.toFinset_card_le used)
      simp at cap; omega
    · simp [fresh,a,b]
  · simp [fresh,a]

private theorem labels_unique (B : Family n) (sep : Separate B) {A D : Finset (Fin n)} (a : A∈B) (d : D∈B)
    {v : Nat} (i : v∈labels A) (j : v∈labels D) : A=D := by
  obtain ⟨p,hp,pv⟩ := mem_image.mp i
  obtain ⟨q,hq,qv⟩ := mem_image.mp j
  by_contra ne; exact disjoint_left.mp (sep A a D d ne) hp ((Fin.ext (pv.trans qv.symm)) ▸ hq)

theorem owners (B : Family n) (sep : Separate B) (e : Edge) (cross : crosses B e) :
    ∃A∈B,∃D∈B,A≠D ∧ e.1∈labels A ∧ e.2∈labels D ∧
      ∀I∈B, touch I e → I=A ∨ I=D := by
  have own (v : Nat) (hv : v∈labels (joined B)) : ∃A∈B,v∈labels A := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨A,hA,hp⟩ := mem_biUnion.mp hp
    exact ⟨A,hA,mem_image.mpr ⟨p,hp,rfl⟩⟩
  obtain ⟨A,a,ha⟩ := own e.1 cross.1.1
  obtain ⟨D,d,hd⟩ := own e.2 cross.1.2
  refine ⟨A,a,D,d,fun eq => cross.2 ⟨A,a,ha,eq ▸ hd⟩,ha,hd,?_⟩
  rintro I hI (p|q)
  · exact Or.inl (labels_unique B sep hI a p ha)
  · exact Or.inr (labels_unique B sep hI d q hd)

private theorem dcons (A : Finset (Fin n)) (e : Edge) (es : List Edge) :
    degree A (e::es) = (if touch A e then 1 else 0)+degree A es := by
  by_cases h : touch A e <;> simp [degree,List.filter_cons,h,Nat.add_comm]

private theorem blocked_bound (B : Family n) (e : Edge) (A D : Finset (Fin n))
    (endpoints : ∀I∈B,touch I e → I=A ∨ I=D) (ts : List (Fin 3 × Edge)) :
    (blocked B e ts).length≤degree A (ts.map Prod.snd)+degree D (ts.map Prod.snd) := by
  induction ts with
  | nil => simp [degree,blocked]
  | cons p ps ih =>
    rw [List.map_cons,dcons,dcons]
    by_cases hits : clash B e p.2
    · obtain ⟨I,hi,he,hp⟩ := hits
      have either : touch A p.2 ∨ touch D p.2 := by rcases endpoints I hi he with rfl|rfl; exact Or.inl hp; exact Or.inr hp
      have yes : clash B e p.2 := ⟨I,hi,he,hp⟩
      have step : (blocked B e (p::ps)).length=(blocked B e ps).length+1 := by simp [blocked,List.filter_cons,yes]
      rw [step]; rcases either with h|h <;> simp [h] <;> omega
    · have stay : (blocked B e (p::ps)).length=(blocked B e ps).length := by simp [blocked,List.filter_cons,hits]
      rw [stay]; omega

private theorem degree_zero (A : Finset (Fin n)) (es : List Edge) (none : ∀e∈es,¬touch A e) : degree A es=0 :=
  List.length_eq_zero.mpr (List.filter_eq_nil_iff.mpr (fun x hx => by simp [none x hx]))

private theorem three_spec (B : Family n) (sep : Separate B) (es : List Edge)
    (external : ∀e∈es,crosses B e) (cap : ∀A∈B,degree A es≤2) :
    (three B es).map Prod.snd=es ∧ ∀A∈B,∀t,degree A (links (three B es) t)≤1 := by
  induction es with
  | nil => simp [three,links,degree]
  | cons e es ih =>
    let ts := three B es
    let used := blocked B e ts
    let k := fresh used
    have oldcap (A : Finset (Fin n)) (a : A∈B) : degree A es≤2 := by
      have b := cap A a; rw [dcons] at b; omega
    obtain ⟨represented,proper⟩ := ih (fun q hq => external q (by simp [hq])) oldcap
    change ts.map Prod.snd=es at represented
    obtain ⟨A,hA,D,hD,_,ha,hd,whereAt⟩ := owners B sep e (external e (by simp))
    have less (I : Finset (Fin n)) (hi : I∈B) (atI : touch I e) : degree I es≤1 := by
      have b := cap I hi; rw [dcons,if_pos atI] at b; omega
    have cost := blocked_bound B e A D whereAt ts
    rw [represented] at cost
    change used.length≤degree A es+degree D es at cost
    have safe : k∉used := avail used (by have a := less A hA (Or.inl ha); have d := less D hD (Or.inr hd); omega)
    refine ⟨?_,?_⟩
    · change e::(ts.map Prod.snd)=e::es; rw [represented]
    intro I hI t
    by_cases same : k=t
    · subst t
      have add : links (three B (e::es)) k = e::links ts k := by
        change links ((k,e)::ts) k = _; simp [links]
      rw [add,dcons]
      by_cases can : touch I e
      · have zero := degree_zero I (links ts k) (fun q hq hI' => by
          obtain ⟨p,hp,pq⟩ := List.mem_map.mp hq
          obtain ⟨inTs,sameColor⟩ := List.mem_filter.mp hp
          apply safe
          exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨inTs,decide_eq_true ⟨I,hI,can,pq ▸ hI'⟩⟩, of_decide_eq_true sameColor⟩)
        rw [if_pos can,zero]
      · rw [if_neg can,zero_add]; exact proper I hI k
    · have stay : links (three B (e::es)) t=links ts t := by
        change links ((k,e)::ts) t = _; simp [links,same]
      rw [stay]; exact proper I hI t

/-- The factor contributions at each tight triangle or square.
Both the matching cap and the exact rounded boundary refer to actual
selected raw matchings, before any use of their costs or optimality. -/
theorem factor_boundaries (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (A : Finset (Fin n)) (large : 3≤A.card) (tight : Tight (physicalBag h c m x w) A) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w; let S := labels A
    boundary S C=0 ∧ boundary S M≤1 ∧ boundary S R=2 := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w; let S := labels A
  have hc : 2*inner S C+boundary S C=2*A.card := hand_first A c
  have hm : 2*inner S M+boundary S M=A.card := (hand_first A m).trans (Nat.one_mul _)
  have size := (OrdinarySourceTightSets.counts h c m x w A).mp tight
  have port := OrdinarySourceTightBoundary.physical h c m x w A tight
  have app (a b : List Edge) : boundary S (a++b)=boundary S a+boundary S b := by simp [boundary,List.filter_append]
  change ((A.card=2 ∧ _) ∨ (A.card=3 ∧ boundary S (C++C++M++M++R)=4) ∨ (A.card=4 ∧ boundary S (C++C++M++M++R)=2)) at port
  change ((A.card=2 ∧ _) ∨ (A.card=3 ∧ inner S C=3 ∧ inner S M=1 ∧ _) ∨ (A.card=4 ∧ inner S C=4 ∧ inner S M=2 ∧ _)) at size
  simp only [app] at port
  change boundary S C=0 ∧ boundary S M≤1 ∧ boundary S R=2
  omega

private theorem boundary_cons (A : Finset (Fin n)) (e : Edge) (es : List Edge) :
    boundary (labels A) (e::es) =
    (if ¬(e.1∈labels A ↔ e.2∈labels A) then 1 else 0)+boundary (labels A) es := by
  by_cases same : e.1∈labels A ↔ e.2∈labels A <;> simp [boundary,List.filter_cons,same,Nat.add_comm]

/-- At each selected block, an external copy that touches the block
crosses its physical cut, even if the family does not cover all cities. -/
theorem connecting_degree (B : Family n) (A : Finset (Fin n)) (hA : A∈B) (es : List Edge) :
    degree A (connecting B es)≤boundary (labels A) es := by
  induction es with
  | nil => simp [degree,connecting,boundary]
  | cons e es ih =>
    rw [boundary_cons]
    by_cases ext : crosses B e
    · have kept : connecting B (e::es)=e::connecting B es := by simp [connecting,List.filter_cons,ext]
      rw [kept,dcons]
      by_cases hits : touch A e
      · have diff : ¬(e.1∈labels A ↔ e.2∈labels A) := by
          intro equiv
          cases hits with
          | inl l => exact ext.2 ⟨A,hA,l,equiv.mp l⟩
          | inr r => exact ext.2 ⟨A,hA,equiv.mpr r,r⟩
        rw [if_pos hits,if_pos diff]; omega
      · rw [if_neg hits]; omega
    · have omitted : connecting B (e::es)=connecting B es := by simp [connecting,List.filter_cons,ext]
      rw [omitted]; omega

private theorem degree_pos (A : Finset (Fin n)) (e : Edge) (es : List Edge) (mem : e∈es) (yes : touch A e) :
    0<degree A es := by
  have hit : e∈es.filter (fun t => decide (touch A t)) := List.mem_filter.mpr ⟨mem,decide_eq_true yes⟩
  apply List.length_pos.mpr; exact List.ne_nil_of_mem hit

def shift (i : Fin 3) : Fin 5 := ⟨2+i.val,by omega⟩
private def uniform (i : Fin 5) (es : List Edge) := es.map (fun e => (i,e))
private def high (ts : List (Fin 3 × Edge)) := ts.map (fun p => (shift p.1,p.2))

def paint (B : Family n) (M R : List Edge) : List (Fin 5 × Edge) :=
  uniform 0 (connecting B M) ++ uniform 1 (connecting B M) ++ high (three B (connecting B R))

private theorem uniform_links (i j : Fin 5) (es : List Edge) :
    links (uniform i es) j = if i=j then es else [] := by
  induction es with
  | nil => simp [uniform,links]
  | cons e es ih =>
    by_cases same : i=j <;> simp [links,uniform,same,List.filter_cons] at ih ⊢ <;> assumption

private theorem high_links (ts : List (Fin 3 × Edge)) (t : Fin 3) :
    links (high ts) (shift t)=links ts t := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    have eq : shift p.1=shift t ↔ p.1=t := by simp [shift,Fin.ext_iff]
    simp only [links,high,List.map_cons,List.filter_cons,eq] at ih ⊢
    split <;> simp [*]

private theorem low_links (ts : List (Fin 3 × Edge)) (k : Fin 5) (low : k.val<2) :
    links (high ts) k=[] := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    have ne : shift p.1≠k := by intro bad; have eq := congrArg Fin.val bad; change 2+p.1.val=k.val at eq; omega
    simp [links,high,List.filter_cons,ne] at ih ⊢; exact ih

private theorem links_append (s t : List (Fin 5 × Edge)) (k : Fin 5) :
    links (s++t) k=links s k++links t k := by simp [links,List.filter_append]

/-- The colored list preserves every inter-block copy in physical input
order. For each of its five colors, each selected block sees at most
one incident copy of that color. -/
theorem physical (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (sep : Separate B)
    (blocks : ∀A∈B,3≤A.card ∧ Tight (physicalBag h c m x w) A) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    let ts := paint B M R
    ts.map Prod.snd=connecting B (physicalBag h c m x w) ∧
      ∀A∈B,∀k,degree A (links ts k)≤1 := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  have caps (A : Finset (Fin n)) (ha : A∈B) :
      boundary (labels A) C=0 ∧ boundary (labels A) M≤1 ∧ boundary (labels A) R=2 :=
    factor_boundaries h c m x w A (blocks A ha).1 (blocks A ha).2
  have noC : connecting B C=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro e he
    have ext := of_decide_eq_true (List.mem_filter.mp he).2
    obtain ⟨A,hA,_,_,_,ha,_,_⟩ := owners B sep e ext
    have p := degree_pos A e _ he (Or.inl ha)
    have cap := (connecting_degree B A hA C).trans_eq (caps A hA).1
    omega
  have mcap (A : Finset (Fin n)) (ha : A∈B) := (connecting_degree B A ha M).trans (caps A ha).2.1
  obtain ⟨repr,proper⟩ := three_spec B sep (connecting B R)
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
    (fun A ha => (connecting_degree B A ha R).trans_eq (caps A ha).2.2)
  change (paint B M R).map Prod.snd=connecting B (C++C++M++M++R) ∧ _
  constructor
  · have app (s t : List Edge) : connecting B (s++t)=connecting B s++connecting B t := by simp [connecting,List.filter_append]
    simp [paint,uniform,high,List.map_map,Function.comp_def,app,noC,repr]
  · intro A hA k
    change degree A (links (paint B M R) k)≤1
    simp only [paint,links_append,uniform_links]
    fin_cases k
    · simpa [low_links (three B (connecting B R)) 0 (by decide)] using mcap A hA
    · simpa [low_links (three B (connecting B R)) 1 (by decide)] using mcap A hA
    · simpa [←show shift 0=(2 : Fin 5) from rfl,high_links] using proper A hA 0
    · simpa [←show shift 1=(3 : Fin 5) from rfl,high_links] using proper A hA 1
    · simpa [←show shift 2=(4 : Fin 5) from rfl,high_links] using proper A hA 2

/-- Union of all selected blocks containing a city. In a separated
family this returns the unique block on covered cities and the empty set
on uncovered cities. -/
def owner (B : Family n) (v : Nat) : Finset (Fin n) :=
  (B.filter (fun A => v∈labels A)).biUnion id

theorem owner_of (B : Family n) (sep : Separate B) (A : Finset (Fin n))
    (hA : A∈B) {v : Nat} (atA : v∈labels A) : owner B v=A := by
  have one : B.filter (fun I => v∈labels I)={A} := by
    ext I
    constructor
    · intro hi; obtain ⟨hb,hv⟩ := mem_filter.mp hi
      exact mem_singleton.mpr (labels_unique B sep hb hA hv atA)
    · intro eq; have same := mem_singleton.mp eq; subst I; exact mem_filter.mpr ⟨hA,atA⟩
  simp [owner,one]

theorem owner_cross (B : Family n) (sep : Separate B) (e : Edge) (ext : crosses B e) :
    owner B e.1∈B ∧ owner B e.2∈B ∧ owner B e.1≠owner B e.2 ∧
    e.1∈labels (owner B e.1) ∧ e.2∈labels (owner B e.2) := by
  obtain ⟨A,hA,D,hD,ne,ha,hd,_⟩ := owners B sep e ext
  rw [owner_of B sep A hA ha,owner_of B sep D hD hd]
  exact ⟨hA,hD,ne,ha,hd⟩

/-- Translate one incident copy per block into the distinct list of all
block endpoints required by the global matching assembly. -/
theorem owner_nodup (B : Family n) (sep : Separate B) (es : List Edge)
    (external : ∀e∈es,crosses B e) (cap : ∀A∈B,degree A es≤1) :
    (es.flatMap (fun e => [owner B e.1,owner B e.2])).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨lo,hi,diff,first,last⟩ := owner_cross B sep e (external e (by simp))
    have no (I : Finset (Fin n)) (hI : I∈B) (yes : touch I e) :
        I∉es.flatMap (fun p => [owner B p.1,owner B p.2]) := by
      intro present; obtain ⟨q,hq,belongs⟩ := List.mem_flatMap.mp present
      obtain ⟨_,_,_,l,r⟩ := owner_cross B sep q (external q (by simp [hq]))
      have touched : touch I q := by
        simp at belongs
        rcases belongs with eq|eq; exact Or.inl (eq ▸ l); exact Or.inr (eq ▸ r)
      have deg := degree_pos I q es hq touched
      have total := cap I hI; rw [dcons,if_pos yes] at total; omega
    have nd := ih (fun q hq => external q (by simp [hq])) (fun A hA => by
      have all := cap A hA; rw [dcons] at all; omega)
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨diff,no _ lo (Or.inl first)⟩,no _ hi (Or.inr last),nd⟩

theorem link_in {k : Nat} (ts : List (Fin k × Edge)) (t : Fin k) (e : Edge) (he : e∈links ts t) :
    e∈ts.map Prod.snd := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩

theorem physical_owner_nodup (h : 5≤n) (c : First n 2) (m : First n 1)
    (x : Perfect (network (relaxed h c m)) (required (relaxed h c m))) (w : Weights)
    (B : Family n) (sep : Separate B)
    (blocks : ∀A∈B,3≤A.card ∧ Tight (physicalBag h c m x w) A) :
    let C := edgeList (chosen c); let M := edgeList (chosen m)
    let R := heavyBag (relaxed h c m) (chosen x) C M w
    ∀k,((links (paint B M R) k).flatMap (fun e => [owner B e.1,owner B e.2])).Nodup := by
  let C := edgeList (chosen c); let M := edgeList (chosen m)
  let R := heavyBag (relaxed h c m) (chosen x) C M w
  let tagged := paint B M R
  obtain ⟨repr,proper⟩ := physical h c m x w B sep blocks
  change ∀k,((links tagged k).flatMap (fun e => [owner B e.1,owner B e.2])).Nodup
  intro k
  apply owner_nodup B sep _ _ (fun A hA => proper A hA k)
  intro e he
  have taggedIn := link_in tagged k e he
  change tagged.map Prod.snd=connecting B (physicalBag h c m x w) at repr
  rw [repr] at taggedIn
  exact of_decide_eq_true (List.mem_filter.mp taggedIn).2

/-- The five color classes partition the original colored occurrences,
including all repeated copies. -/
theorem partition (tagged : List (Fin 5 × Edge)) :
    ((List.finRange 5).flatMap (links tagged)).Perm (tagged.map Prod.snd) :=
  OrdinaryTightRainbowGlue.by_color tagged Prod.fst Prod.snd

end OrdinaryTightRainbowExternal
#print axioms OrdinaryTightRainbowExternal.owners
#print axioms OrdinaryTightRainbowExternal.factor_boundaries
#print axioms OrdinaryTightRainbowExternal.physical
#print axioms OrdinaryTightRainbowExternal.physical_owner_nodup
#print axioms OrdinaryTightRainbowExternal.partition
