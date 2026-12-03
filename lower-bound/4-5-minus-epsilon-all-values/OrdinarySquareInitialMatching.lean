import OrdinarySquareWireClasses
import OrdinaryInitialOptimizationFactor
import Mathlib.Data.List.Perm.Subperm

/-! Recover the matching on four corners from the actual original edges.
Exactly two selected internal edges and global degree one force one of the
three pairings. The partner tests use the given edge list itself. -/
namespace OrdinarySquareInitialMatching
open OrdinaryColors OrdinarySixPortSquares OrdinarySquareWireClasses PathSplice
open scoped BigOperators

def inside (f : Nat → Nat) (es : List Edge) :=
  es.filter (fun e => e.1 ∈ towns.map f ∧ e.2 ∈ towns.map f)
def has (es : List Edge) (a b : Nat) := es.any (fun e => edge e.1 e.2 == edge a b)
def kind (f : Nat → Nat) (es : List Edge) : Mating :=
  if has es (f 0) (f 1) then 0 else if has es (f 0) (f 3) then 1 else 2
def localMates (f : Nat → Nat) (m : Mating) := ((mates m).map side).map (remap f)

private theorem eq_ends {a b c d : Nat} :
    edge a b = edge c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp only [edge,Prod.mk.injEq]; omega

private theorem canon (a b : Nat) : edge (edge a b).1 (edge a b).2 = edge a b := by
  by_cases le : a≤b
  · simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : b≤a := by omega
    simp [edge,Nat.min_eq_right ge,Nat.max_eq_left ge,Nat.min_eq_left ge,Nat.max_eq_right ge]

private theorem corner_mem (q : Corner) : q.val ∈ towns := by
  exact (by decide : ∀ i : Corner, i.val ∈ towns) q

private theorem inside_has (f : Nat → Nat) (es : List Edge) (q r : Corner) :
    has es (f q.val) (f r.val) = has (inside f es) (f q.val) (f r.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [has,has,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨e,he,eq⟩
    have qin : f q.val ∈ towns.map f := List.mem_map.mpr ⟨_,corner_mem q,rfl⟩
    have rin : f r.val ∈ towns.map f := List.mem_map.mpr ⟨_,corner_mem r,rfl⟩
    have insideE : e.1 ∈ towns.map f ∧ e.2 ∈ towns.map f := by
      rcases eq_ends.mp (beq_iff_eq.mp eq) with h|h
      · exact ⟨h.1.symm ▸ qin,h.2.symm ▸ rin⟩
      · exact ⟨h.1.symm ▸ rin,h.2.symm ▸ qin⟩
    exact ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true insideE⟩,eq⟩
  · rintro ⟨e,he,eq⟩
    exact ⟨e,(List.mem_filter.mp he).1,eq⟩

private def pairsOf (x y z t : Corner) := [edge x.val y.val,edge z.val t.val]
private theorem catalogue : ∀ x y z t : Corner, [x,y,z,t].Nodup →
    ((mates (kind id (pairsOf x y z t))).map side).Perm (pairsOf x y z t) := by decide

private theorem named_eq (f : Nat → Nat) (inj : Function.Injective (fun q : Corner => f q.val))
    (x y z t : Corner) :
    (edge (f x.val) (f y.val) == edge (f z.val) (f t.val)) =
    (edge x.val y.val == edge z.val t.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq,eq_ends,eq_ends]
  have eq (a b : Corner) : f a.val = f b.val ↔ a.val = b.val := by
    constructor
    · exact fun h => congrArg Fin.val (inj h)
    · exact congrArg f
  simp only [eq]

private theorem named_has (f : Nat → Nat) (inj : Function.Injective (fun q : Corner => f q.val))
    (x y z t a b : Corner) :
    has ((pairsOf x y z t).map (remap f)) (f a.val) (f b.val) =
    has (pairsOf x y z t) a.val b.val := by
  simp only [pairsOf,List.map_cons,List.map_nil,remap_edge,has,List.any_cons,List.any_nil,
    canon,Bool.or_false,named_eq f inj]

private theorem corner_of_mem {f : Nat → Nat} {u : Nat} (h : u ∈ towns.map f) :
    ∃ q : Corner, f q.val = u := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have small : q<4 := by have h : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by simpa [towns] using hq;
                         omega
  exact ⟨⟨q,small⟩,rfl⟩

private theorem endpoint_sub {xs ys : List Edge} (s : xs.Sublist ys) : (endpoints xs).Sublist (endpoints ys) := by
  induction s with
  | slnil => exact .slnil
  | cons e _ ih => exact (ih.cons e.2).cons e.1
  | cons₂ e _ ih => exact (ih.cons₂ e.2).cons₂ e.1

theorem local_bag (f : Nat → Nat) (es : List Edge)
    (inj : Function.Injective (fun q : Corner => f q.val))
    (strict : ∀ e∈es, e.1 < e.2) (nd : (endpoints es).Nodup)
    (two : (inside f es).length=2) :
    (localMates f (kind f es)).Perm (inside f es) := by
  have extract : ∃ e e', inside f es=[e,e'] := by
    cases h : inside f es with
    | nil => simp [h] at two
    | cons e tail =>
      cases tail with
      | nil => simp [h] at two
      | cons e' rest =>
        have len : rest.length=0 := by rw [h] at two; simp only [List.length_cons] at two; omega
        obtain rfl : rest=[] := List.length_eq_zero.mp len
        exact ⟨e,e',rfl⟩
  obtain ⟨e,e',eq⟩ := extract
  have info {d} (hd : d ∈ [e,e']) : d ∈ es ∧ d.1 ∈ towns.map f ∧ d.2 ∈ towns.map f := by
    rw [←eq] at hd
    exact ⟨(List.mem_filter.mp hd).1,of_decide_eq_true (List.mem_filter.mp hd).2⟩
  have h1 := info (d:=e) (by simp)
  have h2 := info (d:=e') (by simp)
  obtain ⟨x,hx⟩ := corner_of_mem h1.2.1
  obtain ⟨y,hy⟩ := corner_of_mem h1.2.2
  obtain ⟨z,hz⟩ := corner_of_mem h2.2.1
  obtain ⟨t,ht⟩ := corner_of_mem h2.2.2
  have norm {u : Edge} (hu : u∈es) : edge u.1 u.2=u := by
    have le := (strict u hu).le
    simp [edge,Nat.min_eq_left le,Nat.max_eq_right le]
  have mapped : (pairsOf x y z t).map (remap f) = inside f es := by
    simp only [pairsOf,List.map_cons,List.map_nil,remap_edge,hx,hy,hz,ht,norm h1.1,norm h2.1,eq]
  have names : [x,y,z,t].Nodup := by
    have sub : (inside f es).Sublist es := List.filter_sublist ..
    have clean := nd.sublist (endpoint_sub sub)
    change (endpoints (inside f es)).Nodup at clean
    rw [eq] at clean
    change [e.1,e.2,e'.1,e'.2].Nodup at clean
    apply List.Nodup.of_map (fun q : Corner => f q.val)
    simpa only [List.map_cons,List.map_nil,hx,hy,hz,ht] using clean
  have read (a b : Corner) : has es (f a.val) (f b.val) = has (pairsOf x y z t) a.val b.val :=
    (inside_has f es a b).trans (mapped ▸ named_has f inj x y z t a b)
  have k : kind f es = kind id (pairsOf x y z t) := by
    unfold kind
    rw [show has es (f 0) (f 1) = _ from read 0 1,show has es (f 0) (f 3)=_ from read 0 3]
    rfl
  unfold localMates
  rw [k,←mapped]
  exact (catalogue x y z t names).map (remap f)

private theorem remap_endpoints (f : Nat → Nat) (es : List Edge) :
    (endpoints (es.map (remap f))).Perm ((endpoints es).map f) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    change ([_,_] ++ _).Perm ([_,_].map f ++ _)
    apply List.Perm.append _ ih
    rcases Nat.le_total (f e.1) (f e.2) with le|ge
    · simp [remap,edge,Nat.min_eq_left le,Nat.max_eq_right le]
    · simp only [remap,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,List.map_cons,List.map_nil]
      exact List.Perm.swap _ _ _

theorem local_nodes (f : Nat → Nat) (m : Mating) :
    (endpoints (localMates f m)).Perm (towns.map f) := by
  apply (remap_endpoints f ((mates m).map side)).trans
  exact ((by decide : ∀ t : Mating, (endpoints ((mates t).map side)).Perm towns) m).map f

private theorem edge_count (es : List Edge) : (endpoints es).length = 2*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => change (e.1::e.2::endpoints es).length = _; simp only [List.length_cons,ih]; omega

private theorem distinct_edges {es : List Edge} (h : (endpoints es).Nodup) : es.Nodup := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp h
    obtain ⟨second,rest⟩ := List.nodup_cons.mp tail
    exact .cons (fun he => second (List.mem_flatMap.mpr ⟨e,he,by simp⟩)) (ih rest)

theorem complete {es xs : List Edge} {n : Nat}
    (m : (endpoints es).Perm (List.range n)) (x : (endpoints xs).Perm (List.range n))
    (sub : xs ⊆ es) : xs.Perm es := by
  obtain ⟨zs,perm,le⟩ := List.subperm_iff.mp ((distinct_edges (x.nodup_iff.mpr (List.nodup_range n))).subperm sub)
  have size := (x.trans m.symm).length_eq
  rw [edge_count,edge_count] at size
  exact (le.eq_of_length (by have := perm.length_eq; omega)) ▸ perm

theorem combined_nodes {I : Type} (ls : List I) (f : I → Nat → Nat) (m : I → Mating) :
    (endpoints (ls.flatMap (fun i => localMates (f i) (m i)))).Perm
      (ls.flatMap (fun i => towns.map (f i))) := by
  induction ls with
  | nil => exact .nil
  | cons i ls ih =>
    simp only [List.flatMap_cons]
    rw [show ∀ x y, endpoints (x++y)=endpoints x++endpoints y from fun _ _ => List.flatMap_append ..]
    exact (local_nodes _ _).append ih

end OrdinarySquareInitialMatching
#print axioms OrdinarySquareInitialMatching.local_bag
