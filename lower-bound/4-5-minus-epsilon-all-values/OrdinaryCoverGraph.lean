import OrdinaryCoverAssembly
import OrdinaryCoverGadgets

/-! A concrete graph of 34 named edge slots for each kite. Unused edge slots
are loops on an isolated demand-zero vertex; they cannot be selected in a
feasible b-matching. Original vertex labels 0 through 3 are local labels. -/
namespace OrdinaryCoverGraph
open OrdinaryDual OrdinaryCoverGadgets OrdinaryCoverAssembly Finset
open scoped BigOperators

abbrev Tag := Fin 34
abbrev Local := Fin 4 ⊕ Fin 18

/-- The city at slot p of its undirected edge. -/
def owner (k : Kite) (p : Nat) :=
  let e := (edges k)[p/2]!
  if p%2 = 0 then e.1 else e.2

private def group (k : Kite) (p : Nat) :=
  match k with | .triangle => p%2 | .square => owner k p

private def lim (k : Kite) := 2*(edges k).length

def live (k : Kite) (t : Tag) : Bool :=
  if t.val < 12 then decide (t.val < lim k)
  else if t.val < 18 then permittedMate k (t.val-12)
  else if t.val < 30 then decide (t.val-18 < lim k)
  else decide (k = .square)

def ends (k : Kite) (t : Tag) : Local × Local :=
  if !live k t then (.inr 17,.inr 17)
  else if t.val < 12 then (.inl ⟨owner k t.val % 4, Nat.mod_lt _ (by decide)⟩,.inr ⟨t.val%18,Nat.mod_lt _ (by decide)⟩)
  else if t.val < 18 then
    let x := 2*(t.val-12)
    (.inr ⟨x%18,Nat.mod_lt _ (by decide)⟩,.inr ⟨(x+1)%18,Nat.mod_lt _ (by decide)⟩)
  else if t.val < 30 then
    let p := t.val-18
    (.inr ⟨p%18,Nat.mod_lt _ (by decide)⟩,.inr ⟨(12+group k p)%18,Nat.mod_lt _ (by decide)⟩)
  else (.inr ⟨(12+(t.val-30))%18,Nat.mod_lt _ (by decide)⟩,.inr 16)

def graph (k : Kite) : Ends Local Tag := ⟨fun t => (ends k t).1,fun t => (ends k t).2⟩

def auxDemand (k : Kite) (a : Fin 18) : Nat :=
  if a.val < 12 then if a.val < lim k then 1 else 0
  else if k = .triangle then if a.val < 14 then 1 else 0
  else if a.val < 17 then 2 else 0

def selected (X : Finset Tag) (t : Nat) : Bool :=
  if h : t < 34 then decide (⟨t,h⟩ ∈ X) else false

def decode (k : Kite) (X : Finset Tag) : State :=
  ⟨selected X,fun e => permittedMate k e && selected X (12+e),
    fun p => selected X (18+p),fun i => selected X (30+i)⟩

def pick (k : Kite) (s : State) : Finset Tag :=
  univ.filter (fun t => live k t &&
    if t.val < 12 then s.out t.val else if t.val < 18 then s.mate (t.val-12)
    else if t.val < 30 then s.aux (t.val-18) else s.hub (t.val-30))

/-- Explicit list of edge tags at each vertex apart from the inert padding
vertex. Each slot appears once for each endpoint in the actual graph. -/
def rowTags (k : Kite) : Local → List Nat
  | .inl v => (slots k).filter (fun p => owner k p == v.val)
  | .inr a =>
    if a.val < 12 then
      if a.val < lim k then [a.val,18+a.val] ++
        (if permittedMate k (a.val/2) then [12+a.val/2] else []) else []
    else if a.val < 16 then
      ((groups k)[a.val-12]?.getD []).map (fun p => 18+p) ++
        (if k = .square then [30+(a.val-12)] else [])
    else if a.val=16 ∧ k = .square then [30,31,32,33] else []

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem basis : ∀ (k : Kite) (v : Local) (t : Tag), v ≠ .inr 17 →
    degreeAt (graph k) v t = (rowTags k v).count t.val := by
  intro k; cases k <;> decide

private theorem counting (X : Finset Tag) (ts : List Nat) :
    (∑ e ∈ X, ts.count e.val) = count (selected X) ts := by
  induction ts with
  | nil => simp [count]
  | cons u us ih =>
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,ih,count,List.map_cons,List.sum_cons]
    have h : (∑ x ∈ X, if u = x.val then 1 else 0 : Nat) = bit (selected X u) := by
      by_cases good : u < 34
      · let t : Tag := ⟨u,good⟩
        have eq (x : Tag) : u = x.val ↔ x=t := ⟨fun h => Fin.ext h.symm,fun h => by subst x; rfl⟩
        simp [eq,selected,good,bit,t]
      · have diff (x : Tag) : u ≠ x.val := by have := x.isLt; omega
        simp [diff,selected,good,bit]
    rw [h]; change count (selected X) us + _ = _ + count (selected X) us
    omega

theorem row_load (k : Kite) (v : Local) (X : Finset Tag) (ok : v ≠ .inr 17) :
    load (graph k) X v = count (selected X) (rowTags k v) := by
  unfold load
  simp only [basis k v _ ok]
  exact counting X _

/-- The selected original incidence count, using both slots for a whole
edge, and just its own slot for a half edge. -/
def originalDegree (k : Kite) (mask : Nat) (v : Fin 4) :=
  count (fun p => mask.testBit (p/2)) (rowTags k (.inl v))

def lifted (k : Kite) (mask : Nat) := pick k (extend k mask)

/-- Every active local tag lies away from the demand-zero padding vertex. -/
private theorem sink (k : Kite) (s : State) :
    load (graph k) (pick k s) (.inr 17) = 0 := by
  have static : ∀ (k : Kite) (t : Tag), live k t = true → degreeAt (graph k) (.inr 17) t = 0 := by
    intro sh; cases sh <;> decide
  apply Finset.sum_eq_zero
  intro t ht
  exact static k t ((Bool.and_eq_true_iff.mp (Finset.mem_filter.mp ht).2).1)

private def outcome (k : Kite) (mask : Nat) : Bool :=
  let X := lifted k mask
  (List.range 17).all (fun a =>
    count (selected X) (rowTags k (.inr ⟨a%18,Nat.mod_lt _ (by decide)⟩))
      == auxDemand k ⟨a%18,Nat.mod_lt _ (by decide)⟩) &&
  (List.range 4).all (fun v =>
    count (selected X) (rowTags k (.inl ⟨v%4,Nat.mod_lt _ (by decide)⟩))
      == originalDegree k mask ⟨v%4,Nat.mod_lt _ (by decide)⟩) &&
  (slots k).all (fun p => selected X p == mask.testBit (p/2))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem tri_output : ∀ m : Fin 8, linear .triangle m = true → outcome .triangle m = true := by decide

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private theorem sq_output : ∀ m : Fin 64, linear .square m = true → outcome .square m = true := by decide

/-- Certificate on the actual named edges of the graph. Original incidences
and selected weighted ports equal those of the tour; every auxiliary demand
is met including the dummy slots. -/
theorem lift_graph (k : Kite) (mask : Nat) (small : mask < 2^(edges k).length)
    (forest : linear k mask = true) :
    (∀ a, load (graph k) (lifted k mask) (.inr a) = auxDemand k a) ∧
    (∀ v, load (graph k) (lifted k mask) (.inl v) = originalDegree k mask v) ∧
    (∀ p ∈ slots k, selected (lifted k mask) p = mask.testBit (p/2)) := by
  have good : outcome k mask = true := by
    cases k with
    | triangle => exact tri_output ⟨mask,small⟩ forest
    | square => exact sq_output ⟨mask,small⟩ forest
  obtain ⟨both,ends⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨aux,city⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨fun a => ?_,fun v => ?_,fun p hp => beq_iff_eq.mp (List.all_eq_true.mp ends p hp)⟩
  · by_cases inert : a=17
    · subst a; rw [lifted,sink]; cases k <;> decide
    · have lt : a.val < 17 := by have := a.isLt; have : a.val ≠ 17 := fun h => inert (Fin.ext h); omega
      have z := beq_iff_eq.mp (List.all_eq_true.mp aux a.val (List.mem_range.mpr lt))
      have eq : (⟨a.val%18,Nat.mod_lt _ (by decide)⟩ : Fin 18) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [row_load k _ _ (by simpa using inert)]
      simpa only [eq] using z
  · have z := beq_iff_eq.mp (List.all_eq_true.mp city v.val (List.mem_range.mpr v.isLt))
    have eq : (⟨v.val%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    rw [row_load k _ _ (by simp)]
    simpa only [eq] using z

/-- The selected weighted edges of any feasible matching obey the half-edge
kite restrictions. No maximality or objective assumption is used here. -/
theorem decode_valid (k : Kite) (X : Finset Tag)
    (covered : ∀ a, load (graph k) X (.inr a) = auxDemand k a) :
    check k (decode k X) = true := by
  let s := decode k X
  have row (p : Fin 18) (ne : p ≠ 17) :
      count (selected X) (rowTags k (.inr p)) = auxDemand k p :=
    (row_load k _ X (by simpa using ne)).symm.trans (covered p)
  have lim12 : lim k ≤ 12 := by cases k <;> decide
  have atSlot (p : Nat) (m : p ∈ slots k) :
      bit (s.out p) + bit (s.mate (p/2)) + bit (s.aux p) = 1 := by
    have lt : p < lim k := List.mem_range.mp m
    let a : Fin 18 := ⟨p,by omega⟩
    have ne : a ≠ 17 := by intro e; have h := congrArg Fin.val e; change p=17 at h; omega
    have h := row a ne
    have a12 : a.val < 12 := by change p < 12; omega
    change bit (selected X p) + bit (permittedMate k (p/2) && selected X (12+p/2)) +
      bit (selected X (18+p)) = 1
    change count (selected X) (rowTags k (.inr a)) = _ at h
    cases t : permittedMate k (p/2) <;>
      simp only [rowTags,auxDemand,a,a12,lt,if_pos,if_true,t,if_false,Bool.false_eq_true,
        Bool.false_and,Bool.true_and,count,List.map_cons,List.sum_cons,List.sum_nil,List.map_nil,
        List.cons_append,List.nil_append,Nat.add_zero,bit] at h ⊢ <;> omega
  have mates : (ix k).all (fun e => !(s.mate e) || permittedMate k e) = true := by
    apply List.all_eq_true.mpr
    intro e _
    change (!(permittedMate k e && selected X (12+e)) || permittedMate k e) = true
    cases permittedMate k e <;> simp
  have remap (ps : List Nat) : count (selected X) (ps.map (fun p => 18+p)) = count s.aux ps := by
    simp [count,List.map_map,Function.comp_def,s,decode]
  change ((slots k).all _ && (ix k).all _ && _) = true
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun p hp => beq_iff_eq.mpr (atSlot p hp)),mates⟩,?_⟩
  cases k with
  | triangle =>
    have a := row 12 (by decide)
    have b := row 13 (by decide)
    change count (selected X) ([0,2,4].map (fun p => 18+p)) = 1 at a
    change count (selected X) ([1,3,5].map (fun p => 18+p)) = 1 at b
    change (groups .triangle).all (fun g => count s.aux g == 1) = true
    rw [remap] at a b
    simp [groups,a,b]
  | square =>
    have h0 := row 12 (by decide); have h1 := row 13 (by decide)
    have h2 := row 14 (by decide); have h3 := row 15 (by decide)
    have h4 := row 16 (by decide)
    change count (selected X) [18+0,18+7,18+8,30+0] = 2 at h0
    change count (selected X) [18+1,18+2,18+10,30+1] = 2 at h1
    change count (selected X) [18+3,18+4,18+9,30+2] = 2 at h2
    change count (selected X) [18+5,18+6,18+11,30+3] = 2 at h3
    change count (selected X) [30+0,30+1,30+2,30+3] = 2 at h4
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr; intro i hi
      have ilt := List.mem_range.mp hi
      apply beq_iff_eq.mpr
      have enum : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases enum with e|e|e|e <;> subst i
      all_goals
        first
        | change count s.aux [0,7,8] + bit (s.hub 0) = 2
        | change count s.aux [1,2,10] + bit (s.hub 1) = 2
        | change count s.aux [3,4,9] + bit (s.hub 2) = 2
        | change count s.aux [5,6,11] + bit (s.hub 3) = 2
        simp only [count,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero,
          s,decode] at *; omega
    · apply beq_iff_eq.mpr; exact h4

theorem decoded_half_count (k : Kite) (X : Finset Tag)
    (covered : ∀ a, load (graph k) X (.inr a) = auxDemand k a) :
    count (decode k X).out (slots k) + 2*count (decode k X).mate (ix k) =
      (match k with | .triangle => 4 | .square => 6) := by
  cases k <;> exact half_count _ _ (decode_valid _ X covered)

/-- The factor solver uses doubled units: each of the two ports for local
edge e carries its whole input weight and every auxiliary edge costs zero. -/
def weightedPorts (k : Kite) (e : Fin 6) : List Nat :=
  if e.val < (edges k).length then [2*e.val,2*e.val+1] else []

def edgePrice (k : Kite) (w : Fin 6 → ℚ) (t : Tag) :=
  ∑ e, (((weightedPorts k e).count t.val : Nat) : ℚ) * w e

def relaxedWeight (k : Kite) (w : Fin 6 → ℚ) (X : Finset Tag) :=
  ∑ e, (count (selected X) (weightedPorts k e) : ℚ) * w e

theorem decoded_weight (k : Kite) (w : Fin 6 → ℚ) (X : Finset Tag) :
    ∑ t ∈ X, edgePrice k w t = relaxedWeight k w X := by
  unfold edgePrice relaxedWeight; rw [sum_comm]
  apply sum_congr rfl; intro e _
  rw [←sum_mul]
  congr 1
  exact_mod_cast counting X (weightedPorts k e)

theorem lifted_score (k : Kite) (mask : Nat) (small : mask < 2^(edges k).length)
    (forest : linear k mask = true) (w : Fin 6 → ℚ) :
    ∑ t ∈ lifted k mask, edgePrice k w t =
      2 * ∑ e : Fin 6, if e.val < (edges k).length ∧ mask.testBit e.val = true then w e else 0 := by
  rw [decoded_weight,mul_sum]
  apply sum_congr rfl; intro e _
  by_cases index : e.val < (edges k).length
  · have left : 2*e.val ∈ slots k := List.mem_range.mpr (by omega)
    have right : 2*e.val+1 ∈ slots k := List.mem_range.mpr (by omega)
    have a := (lift_graph k mask small forest).2.2 _ left
    have b := (lift_graph k mask small forest).2.2 _ right
    have x : 2*e.val/2 = e.val := by omega
    have y : (2*e.val+1)/2 = e.val := by omega
    rw [x] at a; rw [y] at b
    cases t : mask.testBit e.val <;> simp [weightedPorts,index,count,a,b,t,bit]
  · simp [weightedPorts,index,count]

end OrdinaryCoverGraph
#print axioms OrdinaryCoverGraph.row_load

#print axioms OrdinaryCoverGraph.lift_graph

#print axioms OrdinaryCoverGraph.decode_valid
#print axioms OrdinaryCoverGraph.decoded_half_count

#print axioms OrdinaryCoverGraph.decoded_weight
#print axioms OrdinaryCoverGraph.lifted_score
