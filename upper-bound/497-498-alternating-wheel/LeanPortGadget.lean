import PathCoverBarrier

/-! Two finite obstructions for encoding binary arc rewards with
in/out pairs in an unrestricted symmetric Hamiltonian-cycle problem.
The import supplies a previously proved exhaustive permutation generator.
Port 2i is the out-port of i and 2i+1 its in-port. -/

namespace PortGadget

open PathCoverBarrier (orders all_orders tourEdgesFrom)
abbrev Port := Fin 6
abbrev City := Fin 3
abbrev Edge := Port × Port

def ports : List Port := [1,2,3,4,5]
def cities : List City := [1,2]

def arcEdges (arcs : List (City × City)) : List Edge :=
  arcs.map (fun (i,j) => PathCoverBarrier.edge ⟨2*i.val, by omega⟩ ⟨2*j.val+1, by omega⟩)

def pairs : List Edge := [(0,1),(2,3),(4,5)]
def cyclic : List (City × City) := [(0,1),(1,2),(2,0)]
def star : List (City × City) := [(0,1),(1,0),(0,2),(2,0)]

def counts (arcs : List (City × City)) (tail : List Port) : Int × Int :=
  let edges := tourEdgesFrom 0 tail
  (edges.countP (pairs.contains ·), edges.countP ((arcEdges arcs).contains ·))

/-- Pair weight p and good-arc weight q represent a rational pair bonus p/q. -/
def score (arcs : List (City × City)) (p q : Int) (tail : List Port) : Int :=
  p * (counts arcs tail).1 + q * (counts arcs tail).2

def directed (arcs : List (City × City)) (last : City) : List City → Nat
  | [] => if (last, 0) ∈ arcs then 1 else 0
  | v :: rest => (if (last, v) ∈ arcs then 1 else 0) + directed arcs v rest

/-- Canonical lift, rooted at the out-port of city 0. -/
def encode (tail : List City) : List Port :=
  tail.flatMap (fun i => [⟨2 * i.val + 1, by omega⟩, ⟨2 * i.val, by omega⟩]) ++ [1]

theorem directed_profiles :
    directed cyclic 0 [1,2] = 3 ∧ directed cyclic 0 [2,1] = 0 ∧
    (∀ t, t.Perm cities → directed star 0 t = 2 ∧ (encode t).Perm ports ∧
      counts star (encode t) = (3,2)) := by
  refine ⟨by decide, by decide, ?_⟩
  have h : (orders cities).all (fun t => decide (directed star 0 t = 2 ∧
    (encode t).Perm ports ∧ counts star (encode t) = (3,2))) = true := by decide
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t (all_orders ht))

/-- A single missing central pair wins when its reward is below two. -/
theorem below_two {p q : Int} (cheap : p < 2 * q) :
    ∃ route : List Port, route.Perm ports ∧
      ∀ t, t.Perm cities → score star p q (encode t) < score star p q route := by
  let route : List Port := [3,2,1,4,5]
  have hs : counts star route = (2,4) := by decide
  refine ⟨route, by decide, ?_⟩
  intro t ht
  have hc := (directed_profiles.2.2 t ht).2.2
  simp only [score, hs, hc]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem cyclic_check : (orders ports).all (fun t =>
    let n := counts cyclic t
    decide (0 ≤ n.1 ∧ n.1 ≤ 3 ∧ 0 ≤ n.2 ∧ n.2 ≤ 3)) = true := by decide

theorem cyclic_bounds {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) {route : List Port}
    (h : route.Perm ports) : 0 ≤ score cyclic p q route ∧ score cyclic p q route ≤ 3*p+3*q := by
  have hc : 0 ≤ (counts cyclic route).1 ∧ (counts cyclic route).1 ≤ 3 ∧
      0 ≤ (counts cyclic route).2 ∧ (counts cyclic route).2 ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp cyclic_check route (all_orders h))
  have hl := Int.mul_nonneg hp hc.1
  have hr := Int.mul_nonneg hq hc.2.2.1
  have hu := Int.mul_le_mul_of_nonneg_left hc.2.1 hp
  have hv := Int.mul_le_mul_of_nonneg_left hc.2.2.2 hq
  unfold score
  rw [Int.mul_comm p 3] at hu
  rw [Int.mul_comm q 3] at hv
  omega

/-- On the directed 3-cycle, the two displayed port tours attain both true
extremes by cyclic_bounds. Yet a source minimum lifts to score 3p, giving
target differential fraction p/(p+q), arbitrarily close to one. -/
theorem cyclic_witnesses (p q : Int) :
    ([2,4,3,1,5] : List Port).Perm ports ∧ (encode [1,2]).Perm ports ∧
    (encode [2,1]).Perm ports ∧ score cyclic p q [2,4,3,1,5] = 0 ∧
    score cyclic p q (encode [1,2]) = 3*p+3*q ∧ score cyclic p q (encode [2,1]) = 3*p := by
  have hl : counts cyclic [2,4,3,1,5] = (0,0) := by decide
  have hh : counts cyclic (encode [1,2]) = (3,3) := by decide
  have hb : counts cyclic (encode [2,1]) = (3,0) := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp only [score, hl, hh, hb] <;> omega

/-- Arithmetic used in the degree-sensitive forcing argument: one of the
two possible 2-opt deletion pairs has weight at most one if all four deleted
edge candidates together weigh at most three. -/
theorem light_exchange (a b c d : Int) (degree_bound : a+b+c+d ≤ 3) :
    a+b ≤ 1 ∨ c+d ≤ 1 := by omega

end PortGadget
