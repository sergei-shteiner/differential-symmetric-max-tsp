import mean_bridge
import transfer

/-! Join bounded-length spanning path forests at zero cost internally. We work
in integer edge units. Repeated entries of a nonempty finite list of forests
represent an arbitrary rational probability law after clearing denominators. -/
namespace CappedShortTour

open CheapForest CheapSplice PathSplice
abbrev Forest := List (PathSplice.Path Nat)
abbrev price {n : Nat} (edges : List (WeightedEdge n)) (i j : Nat) : Int :=
  (graph edges i j : Int)
def slots (f : Forest) (i : Nat) := (allSlots f).count i
def pairTotal {n : Nat} (edges : List (WeightedEdge n)) (f : Forest) :=
  edgeSum edges (fun e => e.weight * (slots f e.u.val * slots f e.v.val))

private theorem bounded_cities (f : Forest) (L : Nat)
    (bound : ∀ p ∈ f, p.vertices.length ≤ L) : (cities f).length ≤ L*f.length := by
  induction f with
  | nil => simp [cities]
  | cons p tail ih =>
    have head := bound p (by simp)
    have rest := ih (fun q hq => bound q (by simp [hq]))
    change (p.vertices ++ cities tail).length ≤ L*(tail.length+1)
    rw [List.length_append, Nat.mul_succ]
    omega

/-- On one realized forest, the bound is on the cost of an actual Hamiltonian
listing constructed by orienting and permuting its paths. -/
theorem join_zero_forest {n L : Nat} (edges : List (WeightedEdge n)) (f : Forest)
    (hL : 0 < L) (large : 2*L ≤ n)
    (spans : (cities f).Perm (List.range n))
    (short : ∀ p ∈ f, p.vertices.length ≤ L)
    (internal : insides (price edges) f = 0) :
    ∃ t : List Nat, t.Perm (List.range n) ∧
      (n-1 : Nat) * (cycleCost (price edges) t).toNat ≤ L * pairTotal edges f := by
  have hn : n ≤ L*f.length := by simpa [spans.length_eq] using bounded_cities f L short
  obtain ⟨a,b,xs,rfl⟩ : ∃ a b xs, f = a::b::xs := by
    cases f with
    | nil => simp at hn; omega
    | cons a tail =>
      cases tail with
      | nil => simp at hn; omega
      | cons b xs => exact ⟨a,b,xs,rfl⟩
  let f : Forest := a::b::xs
  let w := price edges
  have sym (i j : Nat) : w i j = w j i := congrArg (fun x : Nat => (x:Int)) (graph_symmetric n edges i j)
  obtain ⟨cs,perm,bound⟩ := splice_below_average w sym a b xs
  let t := cities (cs.map orient)
  refine ⟨t, (hamiltonian perm spans (List.nodup_range n)).1, ?_⟩
  change insides w _ = 0 at internal
  rw [internal, Int.sub_zero] at bound
  have diag := directed_diag (four w) a b xs
  have pos := itotal_nonneg (fun p : Path Nat => four w p p)
    (fun p => by simp [four, w, price]; omega) f
  have gridBound : 4*((xs.length:Int)+1) * cycleCost w t ≤ iGrid (four w) f f := by
    change 0 ≤ total (fun p => four w p p) (a::b::xs) at pos
    change 4*((xs.length:Int)+1) * cycleCost w t ≤ _ at bound
    change _ ≤ iGrid (four w) (a::b::xs) (a::b::xs)
    omega
  rw [four_grid, grid_cast, graph_grid] at gridBound
  change _ ≤ (↑(2 * pairTotal edges f) : Int) at gridBound
  have cost_nn : 0 ≤ cycleCost w t := by
    cases t with
    | nil => exact Int.le_refl 0
    | cons x tail => exact MeanBridge.nonnegative_walk (graph edges) x x tail
  have castCost := Int.toNat_of_nonneg cost_nn
  have base : (4*(xs.length+1))*(cycleCost w t).toNat ≤ 2*pairTotal edges f := by
    apply Int.ofNat_le.mp
    simpa [castCost] using gridBound
  have size : n-1 ≤ 2*(L*(xs.length+1)) := by
    simp only [List.length_cons, Nat.mul_succ] at hn ⊢
    omega
  have costSize := Nat.mul_le_mul_right (cycleCost w t).toNat size
  have scaled := Nat.mul_le_mul_left L base
  let c := (cycleCost w t).toNat
  change (n-1)*c ≤ L*pairTotal edges f
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    2*((n-1)*c) ≤ 2*((2*(L*(xs.length+1)))*c) := Nat.mul_le_mul_left 2 costSize
    _ = L*((4*(xs.length+1))*c) := by
      change 2*((2*(L*(xs.length+1)))*c) = L*(((2*2)*(xs.length+1))*c)
      ac_rfl
    _ ≤ L*(2*pairTotal edges f) := scaled
    _ = 2*(L*pairTotal edges f) := Nat.mul_left_comm ..

/-- The nonnegative clipped maximum pays for twice the total undirected edge
weight divided by n-1. The proof constructs a Hamiltonian listing. -/
theorem total_edges_le {n : Nat} (hn : 2 ≤ n) (edges : List (WeightedEdge n)) (H : Nat)
    (maximum : ∀ t : List Nat, t.Perm (List.range n) → cycleCost (price edges) t ≤ (H:Int)) :
    2*edgeSum edges WeightedEdge.weight ≤ (n-1)*H := by
  obtain ⟨a,b,xs,pr⟩ : ∃ a b xs, List.range n = a::b::xs := by
    cases he : List.range n with
    | nil => have := congrArg List.length he; simp at this; omega
    | cons a tail =>
      cases tail with
      | nil => have := congrArg List.length he; simp at this; omega
      | cons b xs => exact ⟨a,b,xs,rfl⟩
  let w := price edges
  obtain ⟨hp,hs⟩ := greedy_spec w a b xs
  have perm : (a::greedyOrder w a b xs).Perm (List.range n) := by
    rw [pr]; exact (hp.trans (by simp)).cons a
  have h := maximum _ perm
  have num := MeanBridge.directed_numerator n edges a b xs (pr ▸ List.Perm.refl _)
  have size : n = xs.length+2 := by simpa using congrArg List.length pr
  change walk w a (greedyOrder w a b xs) a ≤ _ at h
  have bound := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ (xs.length:Int)+1 by omega)
  change directedPairs w a b xs = _ at num
  have result : 2*(edgeSum edges WeightedEdge.weight:Int) ≤ ((xs.length:Int)+1)*H := by omega
  have count : n-1 = xs.length+1 := by omega
  rw [count]
  exact Int.ofNat_le.mp (by simpa using result)

private theorem list_add {A : Type} (fs : List A) (f g : A → Nat) :
    (fs.map (fun x => f x + g x)).sum = (fs.map f).sum + (fs.map g).sum := by
  induction fs <;> simp_all [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem list_scale {A : Type} (fs : List A) (a : Nat) (g : A → Nat) :
    (fs.map (fun x => a * g x)).sum = a * (fs.map g).sum := by
  induction fs <;> simp_all [Nat.mul_add]

private theorem list_pair_total {n : Nat} (edges : List (WeightedEdge n)) (fs : List Forest)
    (L : Nat) (moment : ∀ e ∈ edges, L^2 * (fs.map (fun f => slots f e.u * slots f e.v)).sum
      ≤ 12*fs.length) :
    L^2 * (fs.map (pairTotal edges)).sum ≤ 12 * fs.length * edgeSum edges WeightedEdge.weight := by
  induction edges with
  | nil =>
    have z : (fs.map (fun _ => 0)).sum = 0 := by induction fs <;> simp_all
    change L^2 * (fs.map (fun _ => 0)).sum ≤ _ * 0
    simp [z]
  | cons e es ih =>
    have tail := ih (fun q hq => moment q (by simp [hq]))
    have head := Nat.mul_le_mul_left e.weight (moment e (by simp))
    change L^2 * (fs.map (fun f => e.weight * (slots f e.u * slots f e.v) + pairTotal es f)).sum ≤ _
    rw [list_add, list_scale, Nat.mul_add]
    change _ ≤ 12*fs.length*(e.weight + edgeSum es WeightedEdge.weight)
    rw [Nat.mul_add]
    apply Nat.add_le_add _ tail
    simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using head

private theorem score_ge_min {A : Type} (xs : List A) (g : A → Nat) (y : Nat)
    (lb : ∀ x ∈ xs, y ≤ g x) : xs.length*y ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun x hx => lb x (by simp [hx]))
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (lb a (by simp)) tail

/-- A distribution of bounded zero path covers with the stated pair moments
implies a real clipped tour of cost at most 6H/L. No short tour, cost bound,
or connector probabilities are supplied by the caller. -/
theorem short_tour_of_pair_moments {n L : Nat} (edges : List (WeightedEdge n))
    (fs : List Forest) (live : fs ≠ []) (hL : 0 < L) (large : 2*L ≤ n)
    (spans : ∀ f ∈ fs, (cities f).Perm (List.range n))
    (short : ∀ f ∈ fs, ∀ p ∈ f, p.vertices.length ≤ L)
    (internal : ∀ f ∈ fs, insides (price edges) f = 0)
    (moment : ∀ e ∈ edges, L^2 * (fs.map (fun f => slots f e.u * slots f e.v)).sum
      ≤ 12*fs.length)
    (H : Nat) (maximum : ∀ t : List Nat, t.Perm (List.range n) → cycleCost (price edges) t ≤ (H:Int)) :
    ∃ t : List Nat, t.Perm (List.range n) ∧ (L:Int)*cycleCost (price edges) t ≤ 6*(H:Int) := by
  have hn : 2 ≤ n := by omega
  let W := edgeSum edges WeightedEdge.weight
  have edgeBound : 2*W ≤ (n-1)*H := total_edges_le hn edges H maximum
  have all := list_pair_total edges fs L moment
  obtain ⟨f,mem,small⟩ : ∃ f ∈ fs, L^2 * pairTotal edges f ≤ 12*W := by
    apply Classical.byContradiction
    intro no
    have low (f) (hf : f ∈ fs) : 12*W+1 ≤ L^2 * pairTotal edges f := by
      by_cases good : L^2 * pairTotal edges f ≤ 12*W
      · exact False.elim (no ⟨f,hf,good⟩)
      · omega
    have count := score_ge_min fs _ _ low
    rw [list_scale] at count
    have mass : 0 < fs.length := List.length_pos.mpr live
    change _ ≤ 12*fs.length*W at all
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] at count all
    omega
  obtain ⟨t,pt,ct⟩ := join_zero_forest edges f hL large (spans f mem) (short f mem) (internal f mem)
  refine ⟨t,pt,?_⟩
  have h1 := Nat.mul_le_mul_left L ct
  have h2 := Nat.mul_le_mul_left 6 edgeBound
  have bound : (n-1)*(L*(cycleCost (price edges) t).toNat) ≤ (n-1)*(6*H) := by
    calc
      _ = L*((n-1)*(cycleCost (price edges) t).toNat) := Nat.mul_left_comm ..
      _ ≤ L*(L*pairTotal edges f) := h1
      _ = L^2*pairTotal edges f := by simp [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 12*W := small
      _ = 6*(2*W) := by rw [← Nat.mul_assoc]
      _ ≤ 6*((n-1)*H) := h2
      _ = _ := Nat.mul_left_comm ..
  have natural := Nat.le_of_mul_le_mul_left bound (show 0 < n-1 by omega)
  have nn : 0 ≤ cycleCost (price edges) t := by
    cases t with
    | nil => exact Int.le_refl 0
    | cons x tail => exact MeanBridge.nonnegative_walk (graph edges) x x tail
  simpa [Int.toNat_of_nonneg nn] using Int.ofNat_le.mpr natural

end CappedShortTour

#print axioms CappedShortTour.join_zero_forest
#print axioms CappedShortTour.total_edges_le
#print axioms CappedShortTour.short_tour_of_pair_moments
