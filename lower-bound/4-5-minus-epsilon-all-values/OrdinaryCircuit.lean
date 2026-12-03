import OrdinaryCoverTour
import OrdinaryDual

/-! Accounting for the ordinary edges in a Hamiltonian tour and in a catalogue
that assigns each original edge to a unique gadget or a plain edge. -/
namespace OrdinaryCircuit
open PathSplice OrdinaryColors OrdinaryCoverTour Finset
open scoped BigOperators

def incidence (v : Nat) (e : Edge) : Nat := (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0)

def hit (v i : Nat) : Nat := if i = v then 1 else 0

theorem edge_incidence (v i j : Nat) : incidence v (edge i j) = hit v i + hit v j := by
  by_cases ij : i ≤ j
  · simp [incidence,edge,hit,Nat.min_eq_left ij,Nat.max_eq_right ij,eq_comm]
  · have ji : j ≤ i := by omega
    simp [incidence,edge,hit,Nat.min_eq_right ji,Nat.max_eq_left ji,eq_comm,add_comm]

private theorem walk_load (v a z : Nat) (xs : List Nat) :
    ((walkEdges a xs z).map (incidence v)).sum =
    hit v a + hit v z + 2 * (xs.map (hit v)).sum := by
  induction xs generalizing a with
  | nil => simp [walkEdges,edge_incidence]
  | cons x xs ih =>
    simp only [walkEdges,List.map_cons,List.sum_cons,edge_incidence,ih]
    omega

theorem circuit_load (tour : List Nat) (v : Nat) :
    ((cycleEdges tour).map (incidence v)).sum = 2 * tour.count v := by
  have count (xs : List Nat) : (xs.map (hit v)).sum = xs.count v := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x = v <;> simp [hit,h,ih,List.count_cons,beq_iff_eq,Nat.add_comm]
  cases tour with
  | nil => rfl
  | cons a xs =>
    rw [cycleEdges,walk_load,count]
    by_cases h : a = v <;> simp [hit,h,List.count_cons,beq_iff_eq] <;> omega

theorem tour_load {n : Nat} (tour : TourAlgorithm.Tour (List.range n)) (v : Fin n) :
    ((cycleEdges tour.val).map (incidence v.val)).sum = 2 := by
  rw [circuit_load]
  have nd := tour.property.nodup_iff.mpr (List.nodup_range n)
  have mem := tour.property.mem_iff.mpr (List.mem_range.mpr v.isLt)
  have c := List.count_eq_one_of_mem nd mem
  omega

private theorem w_edge (w : TourAlgorithm.Weights) (sym : ∀ i j, w i j = w j i) (a b : Nat) :
    w (edge a b).1 (edge a b).2 = w a b := by
  by_cases h : a ≤ b
  · simp [edge,Nat.min_eq_left h,Nat.max_eq_right h]
  · have h' : b ≤ a := by omega
    simpa [edge,Nat.min_eq_right h',Nat.max_eq_left h'] using sym b a

theorem circuit_cost (w : TourAlgorithm.Weights) (sym : ∀ i j, w i j = w j i) (tour : List Nat) :
    ((cycleEdges tour).map (fun e => w e.1 e.2)).sum = cycleCost w tour := by
  have path (a z : Nat) (xs : List Nat) :
      ((walkEdges a xs z).map (fun e => w e.1 e.2)).sum = walk w a xs z := by
    induction xs generalizing a with
    | nil => simp [walkEdges,walk,w_edge w sym]
    | cons x xs ih => simp [walkEdges,walk,w_edge w sym,ih]
  cases tour with
  | nil => rfl
  | cons a xs => exact path a a xs

/-- Selection by membership in the tour. Inactive padding slots can be
excluded from the catalogue. Different active slots must name different
undirected edges. -/
theorem catalogue_sum {A R : Type*} [DecidableEq A] [AddCommMonoid R]
    (slots : Finset A) (key : A → Edge) (inject : Set.InjOn key ↑slots)
    (tour : List Nat) (simple : tour.Nodup) (large : 3 ≤ tour.length)
    (covers : ∀ e ∈ cycleEdges tour, ∃ a ∈ slots, key a = e) (f : Edge → R) :
    ∑ a ∈ slots.filter (fun a => key a ∈ cycleEdges tour), f (key a) =
      ((cycleEdges tour).map f).sum := by
  let chosen := slots.filter (fun a => key a ∈ cycleEdges tour)
  have eq : chosen.image key = (cycleEdges tour).toFinset := by
    ext e
    simp only [chosen,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨a,⟨_,mem⟩,rfl⟩; exact mem
    · intro h
      obtain ⟨a,ha,ea⟩ := covers e h
      exact ⟨a,⟨ha,ea ▸ h⟩,ea⟩
  have inj : Set.InjOn key ↑chosen := inject.mono (show (↑chosen : Set A) ⊆ ↑slots from
    fun _ h => (Finset.mem_filter.mp h).1)
  change ∑ a ∈ chosen, f (key a) = _
  rw [← Finset.sum_image inj,eq]
  exact List.sum_toFinset f (simple_cycle tour simple large)

end OrdinaryCircuit
#print axioms OrdinaryCircuit.edge_incidence
#print axioms OrdinaryCircuit.circuit_load
#print axioms OrdinaryCircuit.tour_load
#print axioms OrdinaryCircuit.circuit_cost
#print axioms OrdinaryCircuit.catalogue_sum
