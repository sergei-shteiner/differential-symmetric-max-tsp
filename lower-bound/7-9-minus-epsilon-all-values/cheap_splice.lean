import cheap_cycles
import path_splice

namespace CheapSplice
open CheapForest

def toBlock : CheapForest.Path → PathSplice.Path Nat
  | .single a => .single a
  | .edge a b => .chain a [] b
  | .triple a b c => .chain a [b] c

def blocks (f : Forest) := f.map toBlock

theorem node_list (p : CheapForest.Path) : (toBlock p).vertices = p.cities := by cases p <;> rfl
theorem endpoint_list (p : CheapForest.Path) :
    [(toBlock p).first,(toBlock p).last] = p.ends := by cases p <;> rfl

theorem inside_cost (w : Nat → Nat → Nat) (p : CheapForest.Path) :
    PathSplice.inside (fun a b => (w a b : Int)) (toBlock p) = (p.cost w : Int) := by
  cases p <;> simp [PathSplice.inside, toBlock, CheapForest.Path.cost, PathSplice.walk]

theorem block_nodes (f : Forest) : PathSplice.cities (blocks f) = vertices f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change (toBlock p).vertices ++ PathSplice.cities (blocks f) = p.cities ++ vertices f
    rw [node_list, ih]

theorem block_endpoints (f : Forest) :
    (blocks f).flatMap (fun p => [p.first,p.last]) = endpoints f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change [(toBlock p).first,(toBlock p).last] ++ (blocks f).flatMap _ =
      p.ends ++ endpoints f
    rw [endpoint_list, ih]

theorem block_cost (w : Nat → Nat → Nat) (f : Forest) :
    PathSplice.insides (fun a b => (w a b : Int)) (blocks f) = (forestCost w f : Int) := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    change PathSplice.inside _ (toBlock p) + PathSplice.insides _ (blocks f) = _
    rw [inside_cost, ih]
    simp [forestCost]

theorem hamiltonian_fromDerangement (n : Nat) (cs : List Cycle) (s : Bits)
    (all : (allCities cs).Perm (List.range n)) (choices : List (PathSplice.Path Nat × Bool))
    (reorder : (choices.map Prod.fst).Perm (blocks (makeForest cs s))) :
    (PathSplice.cities (choices.map PathSplice.orient)).Perm (List.range n) ∧
    (PathSplice.cities (choices.map PathSplice.orient)).Nodup := by
  apply PathSplice.hamiltonian reorder _ (List.nodup_range n)
  rw [block_nodes]
  exact (makeForest_covers cs s).trans all

theorem inside_fromDerangement (n : Nat) (cs : List Cycle) (s : Bits) (d : Nat → Nat)
    (w : Nat → Nat → Nat) (cert : ∀ c ∈ cs, c.certifies d)
    (all : (allCities cs).Perm (List.range n)) (zero : ∀ i < n, w i (d i) = 0) :
    PathSplice.insides (fun a b => (w a b : Int)) (blocks (makeForest cs s)) = 0 := by
  rw [block_cost, makeForest_fromAssignment n cs s d w cert all zero]
  rfl

def nTotal {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a :: tail => f a + nTotal f tail

theorem nTotal_add {A : Type} (f g : A → Nat) (L : List A) :
    nTotal (fun x => f x + g x) L = nTotal f L + nTotal g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [nTotal, ih]; omega

theorem nTotal_zero {A : Type} (L : List A) : nTotal (fun _ => 0) L = 0 := by
  induction L <;> simp_all [nTotal]

theorem nTotal_indicator (L : List Nat) (i k : Nat) :
    nTotal (fun t => if t=i then k else 0) L = L.count i * k := by
  induction L with
  | nil => simp [nTotal]
  | cons a L ih =>
    by_cases he : a = i <;>
      simp [nTotal, List.count_cons, he, ih, beq_iff_eq, Nat.add_mul] <;> omega

def grid (w : Nat → Nat → Nat) (L R : List Nat) := nTotal (fun a => nTotal (w a) R) L

theorem grid_add (w z : Nat → Nat → Nat) (L R : List Nat) :
    grid (fun a b => w a b + z a b) L R = grid w L R + grid z L R := by
  simp only [grid, nTotal_add]

def arc (u v k a b : Nat) := if a=u then (if b=v then k else 0) else 0

theorem grid_arc (u v k : Nat) (L R : List Nat) :
    grid (arc u v k) L R = k*(L.count u * R.count v) := by
  have eq (a : Nat) : nTotal (arc u v k a) R = if a=u then R.count v*k else 0 := by
    change nTotal (fun b => if a=u then (if b=v then k else 0) else 0) R = _
    by_cases h : a=u <;> simp [h, nTotal_indicator, nTotal_zero]
  simp only [grid, eq, nTotal_indicator, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

def graph {n : Nat} (edges : List (WeightedEdge n)) (a b : Nat) : Nat :=
  edgeSum edges (fun e => arc e.u e.v e.weight a b + arc e.v e.u e.weight a b)

theorem graph_grid (n : Nat) (edges : List (WeightedEdge n)) (L : List Nat) :
    grid (graph edges) L L =
      2*edgeSum edges (fun e => e.weight * (L.count e.u.val * L.count e.v.val)) := by
  induction edges with
  | nil =>
    change nTotal (fun _ => nTotal (fun _ => 0) L) L = 2*0
    simp [nTotal_zero]
  | cons e tail ih =>
    change grid (fun a b => (arc e.u e.v e.weight a b + arc e.v e.u e.weight a b) +
      graph tail a b) L L = 2*(e.weight*(L.count e.u.val*L.count e.v.val) + _)
    rw [grid_add, grid_add, grid_arc, grid_arc, ih, Nat.mul_add, Nat.mul_comm (L.count e.v.val)]
    omega

theorem physicalMinimumGrid (n : Nat) (hn : 4 ≤ n) (cs : List Cycle)
    (all : (allCities cs).Perm (List.range n)) (edges : List (WeightedEdge n)) (minimum : Nat)
    (join : ∀ s,
      2*(minimum*(2*((makeForest cs s).length-1))) ≤
        grid (graph edges) (endpoints (makeForest cs s)) (endpoints (makeForest cs s))) :
    minimum*(n-2) ≤ edgeSum edges WeightedEdge.weight := by
  apply physicalMinimum n hn cs all edges minimum
  intro s
  have h := join s
  rw [graph_grid] at h
  omega

def iGrid {A : Type} (w : A → A → Int) (L R : List A) : Int :=
  PathSplice.total (fun a => PathSplice.total (w a) R) L

theorem itotal_add {A : Type} (f g : A → Int) (L : List A) :
    PathSplice.total (fun x => f x + g x) L = PathSplice.total f L + PathSplice.total g L := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [PathSplice.total, ih]; omega

theorem itotal_nonneg {A : Type} (f : A → Int) (hf : ∀ a, 0 ≤ f a) (L : List A) :
    0 ≤ PathSplice.total f L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a L ih => exact Int.add_nonneg (hf a) ih

theorem iGrid_perm {A : Type} (w : A → A → Int) {L R : List A} (h : L.Perm R) :
    iGrid w L L = iGrid w R R := by
  unfold iGrid
  rw [PathSplice.total_perm _ h]
  apply PathSplice.total_congr_mem
  intro a _
  exact PathSplice.total_perm _ h

theorem iGrid_cons {A : Type} (w : A → A → Int) (z : A) (L : List A) :
    iGrid w (z::L) (z::L) = iGrid w L L + w z z + PathSplice.total (fun a => w z a+w a z) L := by
  simp only [iGrid, PathSplice.total, itotal_add]
  omega

theorem directed_diag {A : Type} (w : A → A → Int) (a b : A) (L : List A) :
    iGrid w (a::b::L) (a::b::L) =
    PathSplice.directedPairs w a b L + PathSplice.total (fun t => w t t) (a::b::L) := by
  induction L with
  | nil => simp [iGrid, PathSplice.total, PathSplice.directedPairs]; omega
  | cons z L ih =>
    have reorder : (a::b::z::L).Perm (z::a::b::L) :=
      List.perm_middle (l₁ := [a,b]) (l₂ := L)
    rw [iGrid_perm w reorder, iGrid_cons, ih]
    simp only [PathSplice.total, PathSplice.directedPairs, itotal_add]
    omega

def allSlots (ps : List (PathSplice.Path Nat)) := ps.flatMap (fun p => [p.first,p.last])

theorem four_row (w : Nat → Nat → Int) (p : PathSplice.Path Nat) (R : List (PathSplice.Path Nat)) :
    PathSplice.total (PathSplice.four w p) R =
      PathSplice.total (w p.first) (allSlots R) + PathSplice.total (w p.last) (allSlots R) := by
  induction R with
  | nil => simp [PathSplice.total, allSlots]
  | cons a R ih =>
    change PathSplice.four w p a + PathSplice.total (PathSplice.four w p) R =
      PathSplice.total _ (a.first::a.last::allSlots R) + PathSplice.total _ (a.first::a.last::allSlots R)
    rw [ih]
    simp only [PathSplice.four, PathSplice.total]
    omega

theorem four_grid (w : Nat → Nat → Int) (L R : List (PathSplice.Path Nat)) :
    iGrid (PathSplice.four w) L R = iGrid w (allSlots L) (allSlots R) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change PathSplice.total (PathSplice.four w p) R + iGrid _ L R =
      PathSplice.total _ (p.first::p.last::allSlots L)
    rw [four_row, ih]
    simp [PathSplice.total, iGrid, Int.add_assoc]

theorem total_cast {A : Type} (f : A → Nat) (L : List A) :
    PathSplice.total (fun a => (f a : Int)) L = (nTotal f L : Int) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp [nTotal, PathSplice.total, ih]

theorem grid_cast (w : Nat → Nat → Nat) (L R : List Nat) :
    iGrid (fun a b => (w a b : Int)) L R = (grid w L R : Int) := by
  unfold iGrid grid
  change PathSplice.total (fun a => PathSplice.total (fun b => (w a b : Int)) R) L = _
  simp only [total_cast]

theorem graph_symmetric (n : Nat) (edges : List (WeightedEdge n)) (a b : Nat) :
    graph edges a b = graph edges b a := by
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    change (arc e.u e.v e.weight a b + arc e.v e.u e.weight a b) + graph tail a b = _
    change _ = (arc e.u e.v e.weight b a + arc e.v e.u e.weight b a) + graph tail b a
    rw [ih]
    unfold arc
    split <;> split <;> split <;> split <;> simp_all

/-- Closed sharp finite theorem. A nonnegative integer-weighted complete
graph is encoded by its list of unordered edge contributions; omitted entries
have weight zero and parallel contributions are added. A lower bound on all
actual Hamiltonian listings (in particular, their minimum) satisfies the
inequality whenever a zero loopless assignment is supplied. -/
theorem minimum_of_derangement (n : Nat) (hn : 4 ≤ n) (edges : List (WeightedEdge n))
    (d : Nat → Nat) (perm : ((List.range n).map d).Perm (List.range n))
    (derange : ∀ x < n, x ≠ d x) (cheap : ∀ x < n, graph edges x (d x) = 0)
    (minimum : Nat) (isLower : ∀ L : List Nat, L.Perm (List.range n) →
      (minimum : Int) ≤ PathSplice.cycleCost (fun a b => (graph edges a b : Int)) L) :
    minimum * (n-2) ≤ edgeSum edges WeightedEdge.weight := by
  obtain ⟨cs,all,cert⟩ := CheapCycles.derangement_cycles d n perm derange
  apply physicalMinimumGrid n hn cs all edges minimum
  intro s
  let f := makeForest cs s
  let w := fun a b => (graph edges a b : Int)
  have cover : (vertices f).Perm (List.range n) := (makeForest_covers cs s).trans all
  have hlen : (vertices f).length = n := by simpa using cover.length_eq
  have hp : 2 ≤ f.length := by have := cities_bound f; omega
  have hpb : 2 ≤ (blocks f).length := by simpa [blocks] using hp
  obtain ⟨a,b,xs,split⟩ : ∃ a b xs, blocks f = a::b::xs := by
    cases he : blocks f with
    | nil => simp [he] at hpb
    | cons a ps =>
      cases ps with
      | nil => simp [he] at hpb
      | cons b xs => exact ⟨a,b,xs,rfl⟩
  have sym (i j : Nat) : w i j = w j i := congrArg (fun x : Nat => (x : Int)) (graph_symmetric n edges i j)
  obtain ⟨choices,reorder,bound⟩ := PathSplice.splice_below_average w sym a b xs
  have order : (choices.map Prod.fst).Perm (blocks f) := split ▸ reorder
  have ham := (hamiltonian_fromDerangement n cs s all choices order).1
  have hz := inside_fromDerangement n cs s d (graph edges) cert all cheap
  change PathSplice.insides w (blocks f) = 0 at hz
  rw [split] at hz
  rw [hz, Int.sub_zero] at bound
  have minBound := Int.mul_le_mul_of_nonneg_left (isLower _ ham)
    (show 0 ≤ 4*((xs.length:Int)+1) by omega)
  have hdir : 4*((xs.length : Int)+1)*(minimum : Int) ≤
      PathSplice.directedPairs (PathSplice.four w) a b xs := Int.le_trans minBound bound
  have diag := directed_diag (PathSplice.four w) a b xs
  have nonneg (p : PathSplice.Path Nat) : 0 ≤ PathSplice.four w p p := by
    simp [PathSplice.four, w]; omega
  have pos := itotal_nonneg _ nonneg (a::b::xs)
  have upper : 4*((xs.length : Int)+1)*(minimum : Int) ≤ iGrid (PathSplice.four w) (a::b::xs) (a::b::xs) := by omega
  rw [← split, four_grid, show allSlots (blocks f) = endpoints f from block_endpoints f,
      grid_cast] at upper
  have sizes : f.length = xs.length+2 := by simpa [blocks] using congrArg List.length split
  change 2*(minimum*(2*(f.length-1))) ≤ grid (graph edges) (endpoints f) (endpoints f)
  rw [sizes]
  have arithmetic : 2*(minimum*(2*(xs.length+2-1))) =
      (4*(xs.length+1))*minimum := by
    have reduce : xs.length+2-1 = xs.length+1 := by omega
    rw [reduce]
    calc
      2*(minimum*(2*(xs.length+1))) = minimum*(2*(2*(xs.length+1))) := Nat.mul_left_comm .. 
      _ = minimum*(4*(xs.length+1)) := by rw [← Nat.mul_assoc 2 2]
      _ = (4*(xs.length+1))*minimum := Nat.mul_comm _ _
  rw [arithmetic]
  exact Int.ofNat_le.mp (by simpa using upper)

end CheapSplice
