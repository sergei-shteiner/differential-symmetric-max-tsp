import OrdinarySixPortSquares
import OrdinarySquareWireGluing

/-! Five spanning path classes on any disjoint union of square rings with
six internal relaxed incidences at every square. The internal half-edge
choice can vary independently from square to square. The wire class of
each link is computed from its two neighbours. Throughout, bags count
parallel copies of original edges exactly. -/

namespace OrdinarySquareWireClasses
open OrdinaryColors OrdinarySixPortSquares OrdinarySquareWireGluing PathSplice
open scoped BigOperators

set_option genSizeOf false in
set_option genInjectivity false in
structure Block where
  city : Nat → Nat
  matching : Mating
  ports : Selection
  enter : Corner
  leave : Corner
  six : ports.admissible = true
  shared : enter = leave → ports.load enter = 0

def renamed (f : Nat → Nat) : Path Nat → Path Nat
  | .single v => .single (f v)
  | .chain x xs y => .chain (f x) (xs.map f) (f y)
def remap (f : Nat → Nat) (e : Edge) : Edge := edge (f e.1) (f e.2)
theorem remap_edge (f : Nat → Nat) (u v : Nat) :
    remap f (edge u v) = edge (f u) (f v) := by
  by_cases le : u ≤ v
  · simp [remap,edge,Nat.min_eq_left le,Nat.max_eq_right le]
  · have ge : v ≤ u := by omega
    simp [remap,edge,Nat.min_eq_right ge,Nat.max_eq_left ge,Nat.min_comm (f v),Nat.max_comm (f v)]
private theorem walk_rename (f : Nat → Nat) (u v : Nat) (xs : List Nat) :
    walkEdges (f u) (xs.map f) (f v) = (walkEdges u xs v).map (remap f) := by
  induction xs generalizing u with
  | nil => simp [walkEdges,remap_edge]
  | cons x xs ih => simp [walkEdges,remap_edge,ih]
theorem edges_rename (f : Nat → Nat) (p : Path Nat) :
    pathEdges (renamed f p) = (pathEdges p).map (remap f) := by
  cases p <;> simp [renamed,pathEdges,walk_rename]
theorem nodes_rename (f : Nat → Nat) (p : Path Nat) :
    (renamed f p).vertices = p.vertices.map f := by cases p <;> simp [renamed,Path.vertices,Path.first,Path.tail]
private theorem end_rename {f : Nat → Nat} {p : Path Nat} {a : Corner} (h : endsAt p a = true) :
    (renamed f p).first = f a.val ∨ (renamed f p).last = f a.val := by
  cases p <;> simp [endsAt,renamed,Path.first,Path.last] at * <;> aesop

private theorem indexed_bag {α β : Type} (f : α → List β) {n : Nat} (p : Fin n → α) :
    (↑((List.ofFn p).flatMap f) : Multiset β) = ∑ i, ↑(f (p i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]; simp only [List.flatMap_cons,←Multiset.coe_add,ih]

private def pair (b : Block) (r : Bool) : Color × Color :=
  let ids : List Color := [0,1,2,3,4]
  let pairs := ids.flatMap (fun i => ids.map (fun j => (i,j)))
  let p := path b.matching (b.ports.half r)
  (pairs.find? (fun (i,j) => i != j && endsAt (p i) b.enter && endsAt (p j) b.leave)).getD (0,0)

private theorem pair_ok (b : Block) (back : Bool) :
    let ij := pair b back
    let p := path b.matching (b.ports.half back)
    ij.1 ≠ ij.2 ∧ endsAt (p ij.1) b.enter = true ∧ endsAt (p ij.2) b.leave = true := by
  obtain ⟨u,v,ne,hu,hv⟩ := boundary_available b.ports b.six b.matching b.enter b.leave b.shared back
  let ids : List Color := [0,1,2,3,4]
  let pairs := ids.flatMap (fun i => ids.map (fun j => (i,j)))
  have full : ∀ i, i ∈ ids := by decide
  have uv : (u,v) ∈ pairs := List.mem_flatMap.mpr ⟨u,full u,List.mem_map.mpr ⟨v,full v,rfl⟩⟩
  let p := path b.matching (b.ports.half back)
  let ok := fun (x : Color × Color) => x.1 != x.2 && endsAt (p x.1) b.enter && endsAt (p x.2) b.leave
  have hvv : ok (u,v) = true := by simp [ok,p,ne,hu,hv]
  have some := List.find?_isSome.mpr ⟨(u,v),uv,hvv⟩
  let ij := (pairs.find? ok).getD (0,0)
  change ij.1 ≠ ij.2 ∧ endsAt (p ij.1) b.enter = true ∧ endsAt (p ij.2) b.leave = true
  have good : ok ij = true := by
    unfold ij
    cases found : pairs.find? ok with
    | none => simp [found] at some
    | some ans => exact List.find?_some found
  simpa [ok,and_assoc] using good

private def permute (a b u v : Color) : Equiv.Perm Color :=
  let f := Equiv.swap a u
  f.trans (Equiv.swap (f b) v)

private theorem permute_slots {a b u v : Color} (ab : a ≠ b) (uv : u ≠ v) :
    permute a b u v a = u ∧ permute a b u v b = v := by
  let f := Equiv.swap a u
  have fa : f a = u := Equiv.swap_apply_left a u
  have diff : u ≠ f b := fun h => ab (f.injective (fa.trans h))
  change (Equiv.swap (f b) v (f a) = u) ∧ (Equiv.swap (f b) v (f b) = v)
  rw [fa,Equiv.swap_apply_of_ne_of_ne diff uv,Equiv.swap_apply_left]
  exact ⟨rfl,rfl⟩

private def order (b : Block) (back : Bool) (cin cout : Color) : Equiv.Perm Color :=
  permute cin cout (pair b back).1 (pair b back).2

def localPath (b : Block) (back : Bool) (cin cout k : Color) : Path Nat :=
  renamed b.city (path b.matching (b.ports.half back) (order b back cin cout k))

private theorem door (b : Block) (r : Bool) (i j : Color) (ne : i ≠ j) :
    ((localPath b r i j i).first = b.city b.enter.val ∨ (localPath b r i j i).last = b.city b.enter.val) ∧
    ((localPath b r i j j).first = b.city b.leave.val ∨ (localPath b r i j j).last = b.city b.leave.val) := by
  have ok := pair_ok b r
  have slots := permute_slots ne ok.1
  unfold localPath order
  rw [slots.1,slots.2]
  exact ⟨end_rename ok.2.1, end_rename ok.2.2⟩

private theorem span (b : Block) (r : Bool) (i j k : Color) :
    (↑(localPath b r i j k).vertices : Multiset Nat) = ↑(towns.map b.city) := by
  apply Multiset.coe_eq_coe.mpr
  rw [localPath,nodes_rename]
  exact ((paths_exact b.matching (b.ports.half r)).1 _).map b.city

def internalDemand (b : Block) (r : Bool) : List Edge :=
  (internally b.matching (b.ports.half r)).map (remap b.city)

private theorem local_edges (b : Block) (r : Bool) (i j : Color) :
    (∑ k, (↑(pathEdges (localPath b r i j k)) : Multiset Edge)) = ↑(internalDemand b r) := by
  let p := path b.matching (b.ports.half r)
  let f := fun k => (↑((pathEdges (p k)).map (remap b.city)) : Multiset Edge)
  change (∑ k, (↑(pathEdges (renamed b.city (p (order b r i j k)))) : Multiset Edge)) = _
  simp_rw [edges_rename]
  change (∑ k, f (order b r i j k)) = _
  rw [Equiv.sum_comp]
  have mapped := ((paths_exact b.matching (b.ports.half r)).2).map (remap b.city)
  have heq := Multiset.coe_eq_coe.mpr mapped
  unfold internalDemand
  rw [←heq]
  unfold classEdges
  rw [List.map_flatMap]
  exact (indexed_bag (fun t => (pathEdges t).map (remap b.city)) p).symm

/-- Local interface for a square in a quotient containing other
types of blocks. Its two wires may have any two distinct final colors. -/
theorem two_port_exact (b : Block) (r : Bool) (cin cout : Color) (different : cin≠cout) :
    let f := fun k => [localPath b r cin cout k]
    (∀ k, (cities (f k)).Perm (towns.map b.city)) ∧
    ((List.finRange 5).flatMap (fun k => classEdges (f k))).Perm (internalDemand b r) ∧
    OrdinaryTwoColors.available (f cin) (b.city b.enter.val) ∧
    OrdinaryTwoColors.available (f cout) (b.city b.leave.val) := by
  dsimp only
  have ends := door b r cin cout different
  refine ⟨?_,?_,?_,?_⟩
  · intro k; simpa [cities] using Multiset.coe_eq_coe.mp (span b r cin cout k)
  · apply Multiset.coe_eq_coe.mp
    have bill := (indexed_bag pathEdges (localPath b r cin cout)).trans (local_edges b r cin cout)
    rw [show List.finRange 5=([0,1,2,3,4]:List Color) by decide]
    simpa [classEdges,List.flatMap_cons] using bill
  · exact ⟨_,List.mem_cons_self ..,ends.1.imp Eq.symm Eq.symm⟩
  · exact ⟨_,List.mem_cons_self ..,ends.2.imp Eq.symm Eq.symm⟩

def scheme {n : Nat} (s : Equiv.Perm (Fin n)) (b : Fin n → Block) (r : Fin n → Bool)
    (k : Color) : Forest :=
  let c := label s
  assembled s c k (fun i => localPath (b i) (r i) (c (s.symm i)) (c i) k)
    (fun i => (b i).city (b i).enter.val) (fun i => (b i).city (b i).leave.val)

def allCities {n : Nat} (b : Fin n → Block) := (List.ofFn b).flatMap (fun v => towns.map v.city)
def links {n : Nat} (s : Equiv.Perm (Fin n)) (b : Fin n → Block) :=
  List.ofFn (fun i => edge ((b i).city (b i).leave.val) ((b (s i)).city (b (s i)).enter.val))

theorem scheme_exact {n : Nat} (s : Equiv.Perm (Fin n)) (fixed : ∀ i, s i ≠ i)
    (b : Fin n → Block) (r : Fin n → Bool) :
    (∀ k, (cities (scheme s b r k)).Perm (allCities b)) ∧
    ((List.ofFn (scheme s b r)).flatMap classEdges).Perm
      ((List.ofFn (fun i => internalDemand (b i) (r i))).flatten ++ links s b) := by
  let c := label s
  let a := fun i => (b i).city (b i).enter.val
  let z := fun i => (b i).city (b i).leave.val
  let p := fun i k => localPath (b i) (r i) (c (s.symm i)) (c i) k
  have sep := label_ne s fixed
  constructor
  · intro k
    apply Multiset.coe_eq_coe.mp
    have h := assembled_nodes s c k (fun i => p i k) a z sep
    rw [show (↑(allCities b) : Multiset Nat) = _ from indexed_bag _ b]
    exact h.trans (Finset.sum_congr rfl fun i _ => span _ _ _ _ _)
  · apply Multiset.coe_eq_coe.mp
    have per (k : Color) := assembled_edges s c k (fun i => p i k) a z sep
      (fun i eq => eq ▸ (door (b i) (r i) _ _ (sep i)).1)
      (fun i eq => eq ▸ (door (b i) (r i) _ _ (sep i)).2)
    rw [indexed_bag,←Multiset.coe_add]
    change (∑ k, (↑(classEdges (assembled s c k (fun i => p i k) a z)) : Multiset Edge)) = _
    simp_rw [per]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : (∑ i, ∑ k, (↑(pathEdges (p i k)) : Multiset Edge)) =
        ↑(List.ofFn (fun i => internalDemand (b i) (r i))).flatten := by
      simp_rw [show ∀ i, (∑ k, (↑(pathEdges (p i k)) : Multiset Edge)) =
        ↑(internalDemand (b i) (r i)) from fun i => local_edges _ _ _ _]
      simpa using (indexed_bag id (fun i => internalDemand (b i) (r i))).symm
    rw [h1,Finset.sum_comm]
    congr 1
    change (∑ i, ∑ k, (if c i = k then {edge (z i) (a (s i))} else 0 : Multiset Edge)) = _
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simpa [links,a,z] using (indexed_bag (fun x : Edge => [x]) (fun i => edge (z i) (a (s i)))).symm

end OrdinarySquareWireClasses

namespace OrdinarySquareWireClasses
open OrdinaryColors OrdinaryCoverGadgets

/-- On three squares a whole relaxed tour can have two links between every
pair of blocks. Every pair of these six link copies then touches a common
block, so a rule allowing at most one wire of each colour at a block fails. -/
def doubledTriangleTour : List Nat := [0,2,4,6,8,10,1,3,5,7,9,11]
def doubledTriangleWires : List Edge := [edge 2 4,edge 3 5,edge 6 8,edge 7 9,edge 10 1,edge 11 0]
def doubledTriangleInside : List Edge := [edge 0 2,edge 1 3,edge 4 6,edge 5 7,edge 8 10,edge 9 11]

theorem doubledTriangle_is_relaxed :
    doubledTriangleTour.Perm (List.range 12) ∧
    (walkEdges 0 doubledTriangleTour.tail 0).Perm (doubledTriangleWires ++ doubledTriangleInside) ∧
    check .square (extend .square 48) = true ∧
    count (extend .square 48).out (slots .square) = 4 := by decide

private def touched (i : Fin 6) : List Nat :=
  let e := doubledTriangleWires[i.val]?.getD (0,0)
  [e.1/4,e.2/4]

theorem doubledTriangle_requires_six_wire_matchings (color : Fin 6 → Fin 5) :
    ∃ i j : Fin 6, i ≠ j ∧ color i = color j ∧ (touched i).any (touched j).contains = true := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by decide)
  have collide : ∀ i j : Fin 6, (touched i).any (touched j).contains = true := by decide
  exact ⟨i,j,ne,eq,collide i j⟩

end OrdinarySquareWireClasses

#print axioms OrdinarySquareWireClasses.doubledTriangle_is_relaxed
#print axioms OrdinarySquareWireClasses.doubledTriangle_requires_six_wire_matchings
