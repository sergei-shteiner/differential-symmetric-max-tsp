import OrdinaryCutDensityKite
import OrdinaryFiveSimpleSource

/-! Cut crossings of the actual original cover and induced rounded-edge
counts on complete marked triangles and squares. -/
namespace OrdinarySourceCutCover
open OrdinaryCutDensity OrdinaryRelaxedCover OrdinaryColors OrdinaryCoverTour
open Finset
open scoped BigOperators

variable {n : Nat}

def crossing (S : Finset Nat) (es : List Edge) :=
  (es.filter (fun e => xor (decide (e.1∈S)) (decide (e.2∈S)))).length

private theorem cross_cons (S : Finset Nat) (a b : Nat) (es : List Edge) :
    crossing S (edge a b::es) = (if xor (decide (a∈S)) (decide (b∈S)) then 1 else 0) + crossing S es := by
  by_cases le : a≤b
  · simp [crossing,edge,Nat.min_eq_left le,Nat.max_eq_right le,List.filter_cons]
    split <;> simp [Nat.add_comm]
  · have ge : b≤a := by omega
    simp [crossing,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,List.filter_cons,Bool.xor_comm]
    split <;> simp_all [Nat.add_comm]

private theorem walk_handshake (S : Finset Nat) (a z : Nat) (vs : List Nat) :
    2*inner S (walkEdges a vs z) + crossing S (walkEdges a vs z) + (if a∈S then 1 else 0) =
      2*num S (a::vs) + (if z∈S then 1 else 0) := by
  have insert (a b : Nat) (es : List Edge) : inner S (edge a b::es) =
      (if a∈S ∧ b∈S then 1 else 0) + inner S es := by
    by_cases le : a≤b
    · simp [inner,edge,Nat.min_eq_left le,Nat.max_eq_right le,List.filter_cons]
      split <;> simp [Nat.add_comm]
    · have ge : b≤a := by omega
      simp [inner,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,List.filter_cons,and_comm]
      split <;> simp_all [Nat.add_comm]
  induction vs generalizing a with
  | nil =>
    rw [walkEdges,insert,cross_cons]
    by_cases ma : a∈S <;> by_cases mz : z∈S <;> simp [ma,mz,num,inner,crossing]
  | cons b vs ih =>
    rw [walkEdges,insert,cross_cons]
    have step := ih b
    have cons : num S (a::b::vs) = (if a∈S then 1 else 0) + num S (b::vs) := by
      by_cases ma : a∈S <;> simp [num,ma,Nat.add_comm]
    rw [cons]
    by_cases ma : a∈S <;> by_cases mb : b∈S <;> simp [ma,mb] at step ⊢ <;> omega

theorem cycle_handshake (S : Finset Nat) (vs : List Nat) :
    2*inner S (circuit vs)+crossing S (circuit vs)=2*num S vs := by
  cases vs with
  | nil => rfl
  | cons a vs => exact Nat.add_right_cancel (walk_handshake S a a vs)

/-- Every partially included cover cycle crosses at least twice with edge
copies counted, regardless of its position in the cover. -/
theorem partial_cycle (S : Finset Nat) (vs : List Nat)
    (hit : ∃ v∈vs,v∈S) (miss : ∃ v∈vs,v∉S) : 2 ≤ crossing S (circuit vs) := by
  have strict := rim_strict S vs hit miss
  change inner S (circuit vs) < num S vs at strict
  have total := cycle_handshake S vs
  omega

def coverEdges (d : Data n) := d.cycles.flatMap (fun vs => circuit (vs.map Fin.val))

def partialCount (d : Data n) (U : Finset (Fin n)) :=
  (univ.filter (fun i : K d =>
    (((d.cycles.get i.val).toFinset ∩ U).Nonempty ∧ ((d.cycles.get i.val).toFinset \ U).Nonempty))).card

theorem sum_rows (U : Finset (Fin n)) (cs : List (List (Fin n))) :
    crossing (U.image Fin.val) (cs.flatMap (fun vs => circuit (vs.map Fin.val))) =
    ∑ i : Fin cs.length, crossing (U.image Fin.val) (circuit ((cs.get i).map Fin.val)) := by
  induction cs with
  | nil => simp [crossing]
  | cons v cs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ,List.flatMap_cons]
    change crossing _ (_ ++ _) = _ + _
    rw [show ∀ x y, crossing (U.image Fin.val) (x++y) = crossing (U.image Fin.val) x + crossing (U.image Fin.val) y
      from fun x y => by simp [crossing,List.filter_append],ih]
    rfl

theorem partial_marked (d : Data n) (U : Finset (Fin n)) :
    2*partialCount d U ≤ crossing (U.image Fin.val) (coverEdges d) := by
  let mixed (i : Fin d.cycles.length) :=
    (((d.cycles.get i).toFinset ∩ U).Nonempty ∧ ((d.cycles.get i).toFinset \ U).Nonempty)
  let A := univ.filter mixed
  let rows := univ.filter (fun k : K d => mixed k.val)
  have size : rows.card ≤ A.card := Finset.card_le_card_of_injOn Subtype.val
    (by intro k hk; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩) (fun _ _ _ _ eq => Subtype.ext eq)
  have each (i : Fin d.cycles.length) (hi : i∈A) :
      2 ≤ crossing (U.image Fin.val) (circuit ((d.cycles.get i).map Fin.val)) := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (mem_filter.mp hi).2
    have ma := mem_inter.mp ha
    have mb := mem_sdiff.mp hb
    apply partial_cycle
    · exact ⟨a.val,List.mem_map_of_mem _ (List.mem_toFinset.mp ma.1),mem_image_of_mem _ ma.2⟩
    · refine ⟨b.val,List.mem_map_of_mem _ (List.mem_toFinset.mp mb.1),?_⟩
      intro yes
      obtain ⟨v,hv,eq⟩ := mem_image.mp yes
      exact mb.2 ((Fin.ext eq : v=b) ▸ hv)
  rw [coverEdges,sum_rows]
  calc
    2*partialCount d U = 2*rows.card := rfl
    _ ≤ 2*A.card := Nat.mul_le_mul_left _ size
    _ = ∑ _i ∈ A, (2:Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ A, crossing (U.image Fin.val) (circuit ((d.cycles.get i).map Fin.val)) := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

open OrdinaryDual OrdinaryKiteCycles OrdinaryKiteCatalogue OrdinaryCoverGraph OrdinaryCoverGadgets
open OrdinaryCoverAssembly OrdinaryCoverCatalogue OrdinaryCoverOutput OrdinaryCoverDecode OrdinaryTourLift

def region (d : Data n) (i : K d) := ((d.cycles.get i.val).toFinset).image Fin.val

private theorem region_length (d : Data n) (i : K d) : (d.cycles.get i.val).length=order (shape d i) := by
  rcases i.property.2 with three|four
  · change _=order (if _ then Kite.triangle else Kite.square)
    rw [if_pos (show (members d.cycles d.mark i).length=3 from three),three]; rfl
  · change _=order (if _ then Kite.triangle else Kite.square)
    rw [if_neg (show (members d.cycles d.mark i).length≠3 from fun x => by change (d.cycles.get i.val).length=3 at x; omega),four]; rfl

private theorem label_at (d : Data n) (i : K d) (q : Fin 4) (active : q.val<order (shape d i)) :
    city d i q=(d.cycles.get i.val)[q.val]'(by rw [region_length]; exact active) := by
  have real : q.val<(d.cycles.get i.val).length := by rwa [region_length]
  dsimp only [city,label,members]; rw [dif_pos real]

theorem region_iff (d : Data n) (i : K d) (x : Fin n) :
    x.val∈region d i ↔ ∃ q : Fin 4, q.val<order (shape d i) ∧ city d i q=x := by
  have len := region_length d i
  constructor
  · intro hx
    obtain ⟨v,hv,eq⟩ := mem_image.mp hx
    obtain rfl : v=x := Fin.ext eq
    obtain ⟨j,entry⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    have cap : order (shape d i)≤4 := by cases shape d i <;> decide
    let q : Fin 4 := ⟨j.val,by have := j.isLt; omega⟩
    have active : q.val<order (shape d i) := len ▸ j.isLt
    exact ⟨q,active,(label_at d i q active).trans entry⟩
  · rintro ⟨q,real,rfl⟩
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (label_at d i q real ▸ List.getElem_mem ..),rfl⟩

private theorem in_edge (S : Finset Nat) (a b : Nat) :
    (edge a b).1∈S ∧ (edge a b).2∈S ↔ a∈S ∧ b∈S := by
  by_cases le : a≤b
  · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : b≤a := by omega
    simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,and_comm]

private theorem endpoints_live : ∀ (k : Kite) (e : Fin 6), e.val < (edges k).length →
    (endsOf k e).1.val<order k ∧ (endsOf k e).2.val<order k := by intro k; cases k <;> decide

private theorem slot_pair : ∀ (k : Kite) (q r : Fin 4), q.val<order k → r.val<order k → q≠r →
    ∃ e : Fin 6, e.val<(edges k).length ∧ (endsOf k e=(q,r) ∨ endsOf k e=(r,q)) := by intro k; cases k <;> decide

private theorem plain_out (d : Data n) (i : K d) (p : P d) :
    ¬ ((plainEdge (plain d) p).1∈region d i ∧ (plainEdge (plain d) p).2∈region d i) := by
  intro both
  have ins := (in_edge (region d i) p.val.1.val p.val.2.val).mp both
  obtain ⟨q,hq,eq⟩ := (region_iff ..).mp ins.1
  obtain ⟨r,hr,er⟩ := (region_iff ..).mp ins.2
  have diff : q≠r := fun h => (ne_of_lt p.property.1) (eq.symm.trans (h ▸ er))
  obtain ⟨e,live,side⟩ := slot_pair (shape d i) q r hq hr diff
  apply p.property.2
  refine ⟨i,e,live,?_⟩
  rcases side with side|side <;> simp [kiteEdge,side,eq,er,edge,Nat.min_comm,Nat.max_comm]

private theorem local_iff (d : Data n) (i j : K d) (e : Fin 6) (live : e.val<(edges (shape d j)).length) :
    let a := kiteEdge (shape d j) (city d j) e
    a.1∈region d i ∧ a.2∈region d i ↔ j=i := by
  let ends := endsOf (shape d j) e
  have real := endpoints_live _ e live
  dsimp only
  rw [show kiteEdge (shape d j) (city d j) e = edge (city d j ends.1).val (city d j ends.2).val from rfl, in_edge]
  constructor
  · intro ab
    obtain ⟨q,active,eq⟩ := (region_iff ..).mp ab.1
    exact disjoint d.large d.cycles d.mark d.unique j i ends.1 q real.1 active eq.symm
  · rintro rfl
    exact ⟨(region_iff ..).mpr ⟨_,real.1,rfl⟩,(region_iff ..).mpr ⟨_,real.2,rfl⟩⟩

private theorem plain_zero (d : Data n) (X : TagSet d) (i : K d) :
    inner (region d i) (plainBag (plain d) (plains d) X)=0 := by
  apply List.length_eq_zero.mpr; apply List.filter_eq_nil_iff.mpr
  intro e he
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
  exact fun yes => plain_out d i p (of_decide_eq_true yes)

private theorem own_count (d : Data n) (i : K d) (parts : K d → List (Fin 6))
    (live : ∀ j e, e∈parts j → e.val<(edges (shape d j)).length) :
    inner (region d i) (kiteBag (shape d) (city d) (indices d) parts)=(parts i).length := by
  let S := region d i
  let packet (j : K d) := (parts j).map (kiteEdge (shape d j) (city d j))
  have one (j : K d) : inner S (packet j) = if j=i then (parts i).length else 0 := by
    by_cases same : j=i
    · subst j; rw [if_pos rfl]
      have yes : (packet i).filter (fun e => e.1∈S ∧ e.2∈S)=packet i := List.filter_eq_self.mpr (by
        intro e h; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        exact decide_eq_true ((local_iff d i i _ (live i _ ht)).mpr rfl))
      unfold inner; rw [yes]; simp [packet]
    · rw [if_neg same]
      apply List.length_eq_zero.mpr; apply List.filter_eq_nil_iff.mpr
      intro e he; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
      exact fun yes => same ((local_iff d i j _ (live j _ ht)).mp (of_decide_eq_true yes))
  have total (ls : List (K d)) : inner S (ls.flatMap packet) = ls.count i * (parts i).length := by
    induction ls with
    | nil => simp [inner]
    | cons h t ih =>
      rw [List.flatMap_cons,show ∀ x y, inner S (x++y)=inner S x+inner S y from fun x y => by simp [inner,List.filter_append],one,ih]
      by_cases e : h=i <;> simp [List.count_cons,e,Nat.add_mul,Nat.add_comm]
  have all : (indices d).toFinset=univ := sort_toFinset (·≤·) (univ : Finset (K d))
  have mem : i∈indices d := List.mem_toFinset.mp (all ▸ mem_univ i)
  have once : (indices d).count i=1 := List.count_eq_one_of_mem (sort_nodup (·≤·) (univ : Finset (K d))) mem
  simpa only [once,one_mul] using total (indices d)

private theorem live_whole (d : Data n) (X : TagSet d) (j : K d) (e : Fin 6)
    (mem : e∈whole (shape d j) (restrict X (some j))) : e.val<(edges (shape d j)).length := by
  by_contra late; have q := (List.mem_filter.mp mem).2; simp [multiplicity,weightedPorts,late,count] at q

private theorem live_single (d : Data n) (X : TagSet d) (j : K d) (e : Fin 6)
    (mem : e∈single (shape d j) (restrict X (some j))) : e.val<(edges (shape d j)).length := by
  by_contra late; have q := (List.mem_filter.mp mem).2; simp [multiplicity,weightedPorts,late,count] at q

/-- Count actual city-labelled edges of the entire chosen rounded factor
inside the marked row. Plain edges and all other gadgets contribute zero. -/
theorem inside_rounded (d : Data n) (X : TagSet d) (a b : K d → List (Fin 6))
    (parts : ∀ j, (a j++b j).Perm (single (shape d j) (restrict X (some j))))
    (i : K d) (C M : List Edge) (F : List Forest) :
    let o := materialize d X a b C M F
    inner (region d i) (o.whole++o.leftHalves)=(whole (shape d i) (restrict X (some i))).length+(a i).length := by
  let S := region d i
  change inner S ((plainBag (plain d) (plains d) X ++ kiteBag (shape d) (city d) (indices d) (fun j => whole (shape d j) (restrict X (some j)))) ++ kiteBag (shape d) (city d) (indices d) a) = _
  rw [show ∀ x y, inner S (x++y)=inner S x+inner S y from fun x y => by simp [inner,List.filter_append]]
  rw [show ∀ x y, inner S (x++y)=inner S x+inner S y from fun x y => by simp [inner,List.filter_append]]
  rw [plain_zero d X i,own_count d i _ (live_whole d X),own_count d i a (by
    intro j e he; exact live_single d X j e ((parts j).mem_iff.mp (List.mem_append_left _ he)))]
  omega

/-- A fully included marked triangle has at most two rounded internal
edges, and a marked square has at most three. This uses cardinality balance
of the two half-edge lists on this one row only. -/
theorem marked_cap (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (a b : K d → List (Fin 6)) (parts : ∀ j, (a j++b j).Perm (single (shape d j) (restrict X (some j))))
    (i : K d) (balance : (a i).length=(b i).length) (C M : List Edge) (F : List Forest) :
    let o := materialize d X a b C M F
    inner (region d i) (o.whole++o.leftHalves) + 1 ≤ order (shape d i) := by
  have equal := inside_rounded d X a b parts i C M F
  have mass := selected_mass (shape d i) (restrict X (some i))
  have cap := (valid d X ok).2 i
  have len := (parts i).length_eq
  rw [List.length_append] at len
  change count (selected (restrict X (some i))) (slots (shape d i)) + 2*_ = _ at cap
  dsimp only at equal ⊢
  have used : 2*((whole (shape d i) (restrict X (some i))).length+(a i).length) =
      count (selected (restrict X (some i))) (slots (shape d i)) := by omega
  have slack : count (selected (restrict X (some i))) (slots (shape d i))+2 ≤ 2*order (shape d i) := by
    cases sh : shape d i with
    | triangle =>
      rw [sh] at cap
      change count (selected (restrict X (some i))) (slots .triangle)+2*_=4 at cap
      change _ ≤ 6
      omega
    | square =>
      rw [sh] at cap
      change count (selected (restrict X (some i))) (slots .square)+2*_=6 at cap
      change _ ≤ 8
      omega
  rw [equal]; omega

/-- The actual heavier rounded bag obeys the strict induced-edge cap on
each entire marked initial-cover cycle for arbitrary integer weights. -/
theorem heavy_marked (d : Data n) (X : TagSet d) (ok : Feasible (network d) (required d) X)
    (i : K d) (C M : List Edge) (w : TourAlgorithm.Weights) :
    inner (region d i) (OrdinaryFiveSimpleSource.heavyBag d X C M w) < ((d.cycles.get i.val).toFinset).card := by
  let a (j : K d) := OrdinaryBalancedRounding.roundedPart (shape d j) (restrict X (some j)) true
  let b (j : K d) := OrdinaryBalancedRounding.roundedPart (shape d j) (restrict X (some j)) false
  have partition (j) : (a j++b j).Perm (single (shape d j) (restrict X (some j))) :=
    OrdinaryBalancedRounding.partition _ _
  have equal : (a i).length=(b i).length := OrdinaryBalancedRounding.equal_sizes _ _
    (OrdinaryBalancedCityDegree.check_local d X ok i)
  have noRepeat : (d.cycles.get i.val).Nodup := (List.nodup_flatten.mp d.unique).1 _ (List.get_mem ..)
  rw [List.toFinset_card_of_nodup noRepeat,region_length]
  unfold OrdinaryFiveSimpleSource.heavyBag OrdinaryColors.heavier
  dsimp only; split
  · exact marked_cap d X ok a b partition i equal C M []
  · exact marked_cap d X ok b a (fun j => List.perm_append_comm.trans (partition j)) i equal.symm C M []

end OrdinarySourceCutCover
#print axioms OrdinarySourceCutCover.partial_marked
#print axioms OrdinarySourceCutCover.marked_cap
#print axioms OrdinarySourceCutCover.heavy_marked
