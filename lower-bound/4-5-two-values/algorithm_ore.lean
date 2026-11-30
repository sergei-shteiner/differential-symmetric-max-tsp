import algorithm_degree
import algorithm_lifting
import Mathlib.Data.List.Cycle

/-! A list of all vertices, without repetitions, with an explicit start.
Each missing edge has unit cost. An actual zero-cost list witnesses Hamiltonicity. -/
namespace BinaryOre
set_option linter.unusedSectionVars false
open Finset BinaryDegree
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev G (V : Type*) := V → V → Bool
def price (g : G V) (u v : V) : ℕ := if g u v then 0 else 1

def order (a : V) (xs : List V) := (a::xs).Nodup ∧ ∀ z, z ∈ a::xs
def hamilton (g : G V) := ∃ a xs, order a xs ∧ pathCharge (price g) a xs a=0

def addEdge (g : G V) (u v x y : V) : Bool :=
  g x y || decide ((x=u ∧ y=v) ∨ (x=v ∧ y=u))

theorem path_split (w : V → V → ℕ) (a b c : V) (xs ys : List V) :
    pathCharge w a (xs ++ b::ys) c = pathCharge w a xs b + pathCharge w b ys c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [pathCharge,ih,Nat.add_assoc]

theorem reverse_charge (w : V → V → ℕ) (sym : ∀ a b, w a b=w b a)
    (a b : V) (xs : List V) : pathCharge w b xs.reverse a = pathCharge w a xs b := by
  induction xs generalizing a with
  | nil => exact sym b a
  | cons x xs ih =>
    rw [List.reverse_cons,show [x]=x::([] : List V) from rfl,path_split,ih]
    simp [pathCharge,sym x a,Nat.add_comm]

theorem moved {a b : V} {xs ys : List V}
    (perm : (a::xs).Perm (b::ys)) (h : order a xs) : order b ys :=
  ⟨perm.nodup_iff.mp h.1,fun x => perm.mem_iff.mp (h.2 x)⟩

theorem rotate_tour (g : G V) (a : V) (xs : List V) (ord : order a xs) (u : V) :
    ∃ ys, order u ys ∧ pathCharge (price g) u ys u=pathCharge (price g) a xs a := by
  rcases List.mem_cons.mp (ord.2 u) with rfl|mem
  · exact ⟨xs,ord,rfl⟩
  · obtain ⟨L,R,eq⟩ := List.mem_iff_append.mp mem
    subst xs
    have same : (a::(L++u::R)).Perm (u::(R++a::L)) := by
      simpa using List.perm_append_comm (l₁ := a::L) (l₂ := u::R)
    refine ⟨R++a::L,moved same ord,?_⟩
    rw [path_split,path_split]; omega

theorem atVertex (g : G V) (ham : hamilton g) (u : V) :
    ∃ xs, order u xs ∧ pathCharge (price g) u xs u=0 := by
  obtain ⟨a,xs,O,c⟩ := ham
  obtain ⟨ys,ord,val⟩ := rotate_tour g a xs O u
  exact ⟨ys,ord,val.trans c⟩

def arcs (a : V) : List V → V → List (V×V)
  | [], b => [(a,b)]
  | x::xs, b => (a,x)::arcs x xs b

theorem arcs_len (a b : V) (xs : List V) : (arcs a xs b).length=xs.length+1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [arcs,ih]

theorem source_count (p : V→Bool) (a b : V) (xs : List V) :
    ((arcs a xs b).filter (fun t => p t.1)).length = ((a::xs).filter p).length := by
  induction xs generalizing a with
  | nil => simp [arcs,List.filter]; split <;> rfl
  | cons x xs ih => simp only [arcs,List.filter]; split <;> simp [ih] <;> rfl

theorem target_count (p : V→Bool) (a b : V) (xs : List V) :
    ((arcs a xs b).filter (fun t => p t.2)).length = ((xs++[b]).filter p).length := by
  induction xs generalizing a with
  | nil => simp [arcs,List.filter]; split <;> rfl
  | cons x xs ih => simp only [arcs,List.cons_append,List.filter]; split <;> simp [ih]

theorem count_list (p : V→Bool) (xs : List V) (nd : xs.Nodup)
    (complete : ∀ t, p t=true → t∈xs) :
    (xs.filter p).length = (univ.filter (fun x => p x)).card := by
  rw [←List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext t
  simp
  exact fun h => complete t h

theorem arc_split (a b x y : V) (xs : List V) (inside : (x,y) ∈ arcs a xs b) :
    ∃ L R, (a::(xs++[b]))=L++x::y::R := by
  induction xs generalizing a with
  | nil =>
    have t : x=a ∧ y=b := by simpa [arcs] using inside
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨[],[],rfl⟩
  | cons v xs ih =>
    rw [arcs,List.mem_cons] at inside
    rcases inside with e|im
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨[],xs++[b],rfl⟩
    · obtain ⟨L,R,hr⟩ := ih v im
      exact ⟨a::L,R,congrArg (List.cons a) hr⟩

theorem pivot_middle {u v x y : V} (xs : List V) (arc : (x,y)∈arcs u xs v)
    (first : x≠u) (last : y≠v) : ∃ L R, xs=L++x::y::R := by
  obtain ⟨L,R,eq⟩ := arc_split u v x y xs arc
  cases L with
  | nil => simp at eq; exact False.elim (first eq.1.symm)
  | cons a L =>
    have eq' := (List.cons.inj eq).2
    induction R using List.reverseRecOn with
    | nil =>
      have final := congrArg List.getLast? eq'
      simp at final
      exact False.elim (last final.symm)
    | append_singleton R z _ =>
      have match' : xs++[v]=(L++x::y::R)++[z] := by simpa using eq'
      have same := congrArg List.length match'
      exact ⟨L,R,List.append_inj_left match' (by simp at same ⊢; omega)⟩


theorem order_length {u : V} {xs : List V} (O : order u xs) :
    (u::xs).length=Fintype.card V := by
  have all : (u::xs).toFinset=univ := by
    apply eq_univ_of_forall
    intro v; exact List.mem_toFinset.mpr (O.2 v)
  rw [←List.toFinset_card_of_nodup O.1,all,card_univ]

/-- Patch any spanning path between the endpoints of an Ore nonedge into
an actual tour, without increasing its count of missing edges. -/
theorem patch_path (g : G V) (sym : ∀ a b, g a b=g b a) (irr : ∀ a, g a a=false)
    {u v : V} (missing : g u v=false) (sum : Fintype.card V≤degree g u+degree g v)
    (xs : List V) (O : order u (xs++[v])) :
    ∃ ys, order u ys ∧ pathCharge (price g) u ys u ≤ pathCharge (price g) u xs v := by
  have srcNd : (u::xs).Nodup :=
    (List.nodup_append.mp (show ((u::xs)++[v]).Nodup from O.1)).1
  have dstNd := (List.nodup_cons.mp O.1).2
  have srcAll (z) (mem : g v z=true) : z∈u::xs := by
    have inall : z∈(u::xs)++[v] := O.2 z
    rcases List.mem_append.mp inall with yes|only
    · exact yes
    · have q : z=v := by simpa using only
      subst z; simp [irr] at mem
  have dstAll (z) (mem : g u z=true) : z∈xs++[v] := by
    rcases List.mem_cons.mp (O.2 z) with rfl|yes
    · simp [irr] at mem
    · exact yes
  have asrc := (source_count (g v) u v xs).trans (count_list _ _ srcNd srcAll)
  have adst := (target_count (g u) u v xs).trans (count_list _ _ dstNd dstAll)
  have card := order_length O
  have len : (arcs u xs v).length <
      ((arcs u xs v).filter (fun p => g v p.1)).length +
      ((arcs u xs v).filter (fun p => g u p.2)).length := by
    rw [asrc,adst,arcs_len]
    change xs.length+1 < degree g v + degree g u
    simp at card
    omega
  obtain ⟨⟨x,y⟩,arc,hvx,huy⟩ := BinaryTourLifting.overlap (fun p : V×V => g v p.1) (fun p => g u p.2) (arcs u xs v) len
  have hx : x≠u := by
    intro ex; change g v x=true at hvx
    rw [ex, sym v u,missing] at hvx; contradiction
  have hy : y≠v := by
    intro ey; change g u y=true at huy
    rw [ey,missing] at huy; contradiction
  obtain ⟨L,R,rfl⟩ := pivot_middle xs arc hx hy
  have pxy : price g x v=0 := by simp [price,sym x v,hvx]
  have pyu : price g y u=0 := by simp [price,sym y u,huy]
  have sym' (a b) : price g a b=price g b a := by rw [price,price,sym a b]
  let newTour := L++x::v::(R.reverse++[y])
  have perm : (u::((L++x::y::R)++[v])).Perm (u::newTour) := by
    simpa [newTour,List.append_assoc] using
      (BinaryTourLifting.exchange_vertices ((u::L)++[x]) y v R)
  refine ⟨newTour,moved perm O,?_⟩
  change pathCharge _ u (L++x::v::(R.reverse++y::[])) u ≤ pathCharge _ u (L++x::y::R) v
  rw [path_split,pathCharge,path_split,reverse_charge _ sym' y v, pathCharge,pxy,pyu,
    path_split,pathCharge]
  omega

omit [Fintype V] in
theorem unchanged_away (g : G V) (u v a b : V) (A : List V)
    (ha : a≠u) (hb : b≠u) (away : ∀ t∈A,t≠u) :
    pathCharge (price (addEdge g u v)) a A b=pathCharge (price g) a A b := by
  induction A generalizing a with
  | nil => simp [pathCharge,price, addEdge,ha,hb]
  | cons x xs ih =>
    have hx := away x (by simp)
    simp [pathCharge,price,addEdge,ha,hx,
      ih x hx (fun t ht => away t (List.mem_cons_of_mem _ ht))]

theorem unchanged_middle (g : G V) (u v : V) (A : List V) (ne : u≠v) (non : A≠[])
    (avoid : ∀ t∈A,t≠u ∧ t≠v) :
    pathCharge (price (addEdge g u v)) u A v=pathCharge (price g) u A v := by
  cases A with
  | nil => contradiction
  | cons x xs =>
    have hx := avoid x (by simp)
    have tail := unchanged_away g u v x v xs hx.1 (Ne.symm ne)
      (fun t mem => (avoid t (by simp [mem])).1)
    simp [pathCharge,price,addEdge, ne,hx.1,hx.2] at tail ⊢
    exact tail

theorem add_symmetric (g : G V) (u v : V) (sym : ∀ x y, g x y=g y x) :
    ∀ x y, addEdge g u v x y=addEdge g u v y x := by
  intro x y
  unfold addEdge
  rw [sym x y]
  congr 2
  apply propext
  constructor <;> rintro (⟨a,b⟩|⟨a,b⟩)
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩

/-- The graph-level Ore lifting theorem. The augmented Hamilton cycle is
first rotated to u and split at v. Unless the new edge is needed the same
cycle works; otherwise the other segment is a spanning original path. -/
theorem lift_arbitrary_tour (g : G V) (sym : ∀ a b, g a b=g b a) (irr : ∀ a, g a a=false)
    {u v : V} (ne : u≠v) (missing : g u v=false)
    (sum : Fintype.card V≤degree g u+degree g v)
    (start : V) (walk : List V) (ord : order start walk) :
    ∃ tail, order u tail ∧ pathCharge (price g) u tail u ≤
      pathCharge (price (addEdge g u v)) start walk start := by
  obtain ⟨tail,O,cost⟩ := rotate_tour (addEdge g u v) start walk ord u
  have vin := (List.mem_cons.mp (O.2 v)).resolve_left (Ne.symm ne)
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp vin
  subst tail
  rw [path_split] at cost
  have noU : u∉A++v::B := (List.nodup_cons.mp O.1).1
  have nd := (List.nodup_cons.mp O.1).2
  have parts := List.nodup_append.mp nd
  have noVB : v∉B := (List.nodup_cons.mp parts.2.1).1
  have avoidA (t) (mem : t∈A) : t≠u ∧ t≠v := by
    constructor
    · rintro rfl; exact noU (List.mem_append_left _ mem)
    · rintro rfl; exact parts.2.2 mem (List.mem_cons_self _ _)
  have avoidB (t) (mem : t∈B.reverse) : t≠u ∧ t≠v := by
    have old := List.mem_reverse.mp mem
    constructor
    · rintro rfl; exact noU (List.mem_append_right _ (List.mem_cons_of_mem _ old))
    · rintro rfl; exact noVB old
  have sy g' (s : ∀ x y, g' x y=g' y x) (x y : V) : price g' x y=price g' y x := by
    simp [price,s x y]
  have sg := sy (addEdge g u v) (add_symmetric _ _ _ sym)
  have sn := sy g sym
  by_cases a : A=[]
  · have non : B≠[] := by
      rintro rfl; subst A
      have size := order_length O
      have maxu : degree g u≤Fintype.card V-2 := by
        have d := card_nonNeighbours g u (irr u)
        have hv : v∈nonNeighbours g u := mem_erase.mpr ⟨Ne.symm ne,by simp [missing]⟩
        have pos := card_pos.mpr ⟨v,hv⟩
        omega
      have maxv : degree g v≤Fintype.card V-2 := by
        have d := card_nonNeighbours g v (irr v)
        have hu : u∈nonNeighbours g v := mem_erase.mpr ⟨ne,by simp [sym v u,missing]⟩
        have pos := card_pos.mpr ⟨u,hu⟩
        omega
      simp at size; omega
    subst A
    have np : B.reverse≠[] := by simpa using non
    have toOld := unchanged_middle g u v B.reverse ne np avoidB
    rw [reverse_charge _ sg] at toOld
    have P : (u::(v::B)).Perm (u::(B.reverse++[v])) := by
      apply List.Perm.cons
      simpa using (List.reverse_perm (v::B)).symm
    obtain ⟨ys,orderY,le⟩ := patch_path g sym irr missing sum B.reverse (moved P O)
    exact ⟨ys,orderY,by omega⟩
  · have oldA := unchanged_middle g u v A ne a avoidA
    by_cases b : B=[]
    · subst B
      obtain ⟨ys,orderY,le⟩ := patch_path g sym irr missing sum A O
      exact ⟨ys,orderY,by omega⟩
    · have nb : B.reverse≠[] := by simpa using b
      have oldB := unchanged_middle g u v B.reverse ne nb avoidB
      rw [reverse_charge _ sg, reverse_charge _ sn] at oldB
      exact ⟨A++v::B,O,by rw [path_split]; omega⟩


theorem ore_lift (g : G V) (sym : ∀ a b, g a b=g b a) (irr : ∀ a, g a a=false)
    {u v : V} (ne : u≠v) (missing : g u v=false)
    (sum : Fintype.card V≤degree g u+degree g v)
    (tour : hamilton (addEdge g u v)) : hamilton g := by
  obtain ⟨a,xs,ord,zero⟩ := tour
  obtain ⟨ys,ordY,val⟩ := lift_arbitrary_tour g sym irr ne missing sum a xs ord
  exact ⟨u,ys,ordY,by omega⟩

theorem no_repeated_path (g : G V) (full : ∀ a b, a≠b → g a b=true)
    (a b : V) (A : List V) (nd : (a::(A++[b])).Nodup) : pathCharge (price g) a A b=0 := by
  induction A generalizing a with
  | nil =>
    have ne : a≠b := by simpa using (List.nodup_cons.mp nd).1
    simp [pathCharge,price,full a b ne]
  | cons x xs ih =>
    have n := List.nodup_cons.mp nd
    have ne : a≠x := by intro h; exact n.1 (by simp [h])
    simp [pathCharge,price,full _ _ ne,ih x n.2]

theorem complete_tour (g : G V) (size : 2≤Fintype.card V)
    (full : ∀ a b, a≠b → g a b=true) : hamilton g := by
  let xs := (univ : Finset V).toList
  have nd := (univ : Finset V).nodup_toList
  have covers (z : V) : z∈xs := by simp [xs]
  have len : 2≤xs.length := by simpa [xs] using size
  match eq : xs with
  | [] => simp [eq] at len
  | [a] => simp [eq] at len
  | a::b::tail =>
    change xs.Nodup at nd
    rw [eq] at nd
    have ns := List.nodup_cons.mp nd
    have nb : a≠b := fun h => ns.1 (by simp [h])
    have nt : (b::(tail++[a])).Nodup := by
      change ((b::tail)++[a]).Nodup
      exact (List.perm_append_comm (l₁ := [a]) (l₂ := b::tail)).nodup_iff.mp nd
    refine ⟨a,b::tail,⟨nd,fun z => eq ▸ covers z⟩,?_⟩
    simp [pathCharge,price,full a b nb,no_repeated_path g full b a tail nt]

def missingPairs (g : G V) : Finset (V×V) :=
  univ.filter (fun e => e.1≠e.2 ∧ g e.1 e.2=false)

theorem missing_decrease (g : G V) (u v : V) (ne : u≠v) (non : g u v=false) :
    (missingPairs (addEdge g u v)).card < (missingPairs g).card := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · refine ⟨(u,v),mem_filter.mpr ⟨mem_univ _,ne,non⟩,?_⟩
    simp [missingPairs,addEdge]
  · intro e he
    obtain ⟨ed,gg⟩ := (mem_filter.mp he).2
    have h : g e.1 e.2=false := (Bool.or_eq_false_iff.mp gg).1
    exact mem_filter.mpr ⟨mem_univ _,ed,h⟩

theorem degree_mono_add (g : G V) (u v x : V) :
    degree g x ≤ degree (addEdge g u v) x := by
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,by simp [addEdge,(mem_filter.mp hz).2]⟩

/-- The closure induction chooses eligible nonedges until saturation. The
measure is the number of missing ordered pairs, and each recursive zero-cost
tour is repaired in the preceding graph by the Ore lifting theorem. -/
theorem chvatal_hamilton (g : G V) (size : 2≤Fintype.card V)
    (sym : ∀ a b, g a b=g b a) (irr : ∀ a, g a a=false)
    (positive : ∀ a, 0<degree g a) (criterion' : criterion g) : hamilton g := by
  generalize eq : (missingPairs g).card = measure
  induction measure using Nat.strong_induction_on generalizing g with
  | h measure ih =>
    by_cases next : ∃ u v, u≠v ∧ g u v=false ∧ Fintype.card V ≤ degree g u+degree g v
    · obtain ⟨u,v,ne,absent,cap⟩ := next
      let G' := addEdge g u v
      have ir (x : V) : G' x x=false := by
        by_cases left : x=u
        · subst x; simp [G',addEdge,irr,ne]
        · simp [G',addEdge,irr,left]
      have smaller : (missingPairs G').card < measure := eq ▸ missing_decrease g u v ne absent
      have rec := ih _ smaller G' (add_symmetric g u v sym) ir
        (fun x => (positive x).trans_le (degree_mono_add g u v x))
        (criterion_mono (degree_mono_add g u v) criterion') rfl
      exact ore_lift g sym irr ne absent cap rec
    · apply complete_tour g size (saturated_complete g irr sym positive criterion' ?_)
      intro x y ne non
      exact lt_of_not_ge (fun too => next ⟨x,y,ne,non,too⟩)

/-- On the complement of any Ore-saturated binary graph the cheapest
Hamilton cycle costs at most the cost of any derangement plus one.
The output is an honest spanning list with distinct vertices. -/
theorem binary_minimum_witness (g : G V) (size : 3≤Fintype.card V)
    (sym : ∀ x y, g x y=g y x) (irr : ∀ x, g x x=false)
    (sat : ∀ x y, x≠y → g x y=false → degree g x+degree g y<Fintype.card V)
    (σ : Equiv.Perm V) (origin : V) :
    ∃ tail, order origin tail ∧ pathCharge (price (complement g)) origin tail origin
      ≤ (expensive (complement g) σ).card+1 := by
  let z := complement g
  let k := (expensive z σ).card+1
  let J := join z k
  have jc : criterion J := assignment_chvatal z σ (complement_closed g irr sat)
  have pop : Fintype.card (V ⊕ Fin k) = Fintype.card V+k := by simp [Fintype.card_sum]
  have ji (x : V⊕Fin k) : J x x=false := by cases x <;> simp [J,join,z,complement]
  have js (x y : V⊕Fin k) : J x y=J y x := by
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change decide (x≠y ∧ g x y=false)=decide (y≠x ∧ g y x=false)
        rw [sym x y]
        by_cases eq : x=y
        · subst y; simp
        · simp [eq,Ne.symm eq]
      | inr d => simp [J,join]
    | inr d =>
      cases y with
      | inl y => simp [J,join]
      | inr e => simp [J,join,eq_comm]
  have pos (x : V⊕Fin k) : 0<degree J x := by
    cases x with
    | inl v => rw [degree_old]; dsimp [k]; omega
    | inr d => rw [degree_new]; omega
  have H := chvatal_hamilton J (by omega) js ji pos jc
  obtain ⟨tail,nd,hcost⟩ := atVertex J H (Sum.inl origin)
  have free : pathCharge (joinPrice z) (.inl origin) tail (.inl origin)=0 := by
    -- A zero-price edge of the joined *simple* graph has zero augmented
    -- charge. Self-loops at a universal vertex also have augmented charge zero.
    have le (a b : V⊕Fin k) : joinPrice z a b≤price J a b := by
      cases a <;> cases b <;> simp [J,joinPrice,join,price]
    have pathLe (a b : V⊕Fin k) (ys : List (V⊕Fin k)) :
        pathCharge (joinPrice z) a ys b ≤ pathCharge (price J) a ys b := by
      induction ys generalizing a with
      | nil => exact le a b
      | cons y ys ih => exact Nat.add_le_add (le a y) (ih y)
    exact Nat.eq_zero_of_le_zero (hcost ▸ pathLe _ _ tail)
  have projected := erase_universals z origin tail nd.1 nd.2 free
  exact ⟨oldVertices tail, ⟨projected.1,projected.2.1⟩,projected.2.2⟩

/-- A closed supergraph of an arbitrary input, obtainable by repeatedly adding
Ore nonedges. Every tour in it can be lifted with at least its binary reward:
the count of missing (zero reward) edges does not increase. -/
theorem preprocess (g : G V) (sym : ∀ a b, g a b=g b a) (irr : ∀ a, g a a=false) :
    ∃ f : G V, (∀ x y, f x y=f y x) ∧ (∀ x, f x x=false) ∧
      (∀ x y, x≠y → f x y=false → degree f x+degree f y<Fintype.card V) ∧
      (∀ x y, g x y=true → f x y=true) ∧
      (∀ a xs, order a xs → ∃ b ys, order b ys ∧
        pathCharge (price g) b ys b ≤ pathCharge (price f) a xs a) := by
  generalize eq : (missingPairs g).card=measure
  induction measure using Nat.strong_induction_on generalizing g with
  | h measure ih =>
    by_cases next : ∃ u v, u≠v ∧ g u v=false ∧ Fintype.card V≤degree g u+degree g v
    · obtain ⟨u,v,ne,absent,cap⟩ := next
      let G' := addEdge g u v
      have ir (x : V) : G' x x=false := by
        by_cases h : x=u
        · subst x; simp [G',addEdge,irr,ne]
        · simp [G',addEdge,irr,h]
      have smaller : (missingPairs G').card<measure := eq ▸ missing_decrease g u v ne absent
      obtain ⟨f,sf,rf,sat,inc,prev⟩ := ih _ smaller G' (add_symmetric g u v sym) ir rfl
      refine ⟨f,sf,rf,sat,fun x y gg => inc x y (by simp [G',addEdge,gg]),?_⟩
      intro a xs ord
      obtain ⟨b,ys,ord',le⟩ := prev a xs ord
      obtain ⟨zs,oz,lz⟩ := lift_arbitrary_tour g sym irr ne absent cap b ys ord'
      exact ⟨u,zs,oz,lz.trans le⟩
    · exact ⟨g,sym,irr,fun x y ne non => lt_of_not_ge (fun h => next ⟨x,y,ne,non,h⟩),
            fun _ _ h => h, fun a xs ord => ⟨a,xs,ord,le_rfl⟩⟩

/-- The two graph reductions in one declaration: from an arbitrary binary
input we obtain a supergraph with lossless reverse tour recovery, and an
explicit tour using at most b+1 of its edges for *any* assignment of cost b. -/
theorem binary_graph_reduction (g : G V) (size : 3≤Fintype.card V)
    (sym : ∀ x y, g x y=g y x) (irr : ∀ x, g x x=false) :
    ∃ f : G V, (∀ x y, g x y=true → f x y=true) ∧
      (∀ a xs, order a xs → ∃ b ys, order b ys ∧
        pathCharge (price g) b ys b ≤ pathCharge (price f) a xs a) ∧
      (∀ (σ : Equiv.Perm V) (a : V), ∃ xs, order a xs ∧
        pathCharge (price (complement f)) a xs a ≤ (expensive (complement f) σ).card+1) := by
  obtain ⟨f,sf,rf,sat,inc,lift⟩ := preprocess g sym irr
  exact ⟨f,inc,lift,binary_minimum_witness f size sf rf sat⟩

#print axioms lift_arbitrary_tour
#print axioms ore_lift
#print axioms chvatal_hamilton
#print axioms binary_minimum_witness
#print axioms binary_graph_reduction

end BinaryOre
