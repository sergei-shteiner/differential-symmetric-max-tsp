import OrdinaryInitialOptimizationFactor
import Mathlib.Tactic.Ring

/-! Local improvement of a simple partial degree factor on rounded natural
prices. Only bounded-size lists of edge additions and removals are generated.
The score and work statements hold for every complete undirected input. -/

namespace OrdinaryFactorLocalSearch
open OrdinaryFactor OrdinaryDual OrdinaryInitialOptimization
open scoped BigOperators

variable {n : Nat}
abbrev EdgeSet (n : Nat) := Finset (EdgeId n)

def Partial (cap : Nat) (x : EdgeSet n) : Prop :=
  ∀ v, ∑ e ∈ x, degreeAt (complete n) v e ≤ cap

def valid (cap : Nat) (x : EdgeSet n) : Bool :=
  (List.finRange n).all (fun v => decide ((∑ e ∈ x, degreeAt (complete n) v e) ≤ cap))

theorem valid_iff (cap : Nat) (x : EdgeSet n) : valid cap x = true ↔ Partial cap x := by
  simp [valid, Partial]

def profit (w : EdgeId n → Nat) (x : EdgeSet n) := ∑ e ∈ x, w e

def LocallyOptimal (q cap : Nat) (w : EdgeId n → Nat) (x : EdgeSet n) : Prop :=
  ∀ add drop : EdgeSet n, add.card ≤ q → drop.card ≤ q+1 →
    Partial cap ((x \ drop) ∪ add) → profit w ((x \ drop) ∪ add) ≤ profit w x

def labels (n : Nat) := (Finset.univ : EdgeSet n).sort (· ≤ ·)

theorem labels_size (n : Nat) : (labels n).length ≤ n^2 := by
  have h := Fintype.card_subtype_le (fun e : Lex (Fin n × Fin n) => (ofLex e).1 < (ofLex e).2)
  change Fintype.card (EdgeId n) ≤ Fintype.card (Fin n × Fin n) at h
  simpa [labels, pow_two] using h

/-- At each of q positions, skip it or pick one edge from the alphabet.
Repeated labels collapse when inserted, so short sets need no padding edge. -/
def bounded {α : Type} [DecidableEq α] (alphabet : List α) : Nat → List (Finset α)
  | 0 => [∅]
  | q+1 =>
    let tail := bounded alphabet q
    tail ++ alphabet.flatMap (fun e => tail.map (insert e))

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (c : Nat)
    (h : ∀ a, (f a).length = c) : (xs.flatMap f).length = xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, h, Nat.add_mul, Nat.add_comm]

theorem bounded_length {α : Type} [DecidableEq α] (as : List α) (q : Nat) :
    (bounded as q).length = (as.length+1)^q := by
  induction q with
  | zero => simp [bounded]
  | succ q ih =>
    have flat := flat_length as (fun e => (bounded as q).map (insert e)) (bounded as q).length
      (fun e => List.length_map _ _)
    simp only [bounded, List.length_append, flat, ih]
    ring

theorem bounded_complete {α : Type} [DecidableEq α] (as : List α) (q : Nat) (x : Finset α)
    (inside : ∀ e∈x, e∈as) (small : x.card ≤ q) : x ∈ bounded as q := by
  induction q generalizing x with
  | zero => simp [bounded, Finset.card_eq_zero.mp (by omega : x.card=0)]
  | succ q ih =>
    by_cases zero : x=∅
    · exact List.mem_append_left _ (ih x inside (by simp [zero]))
    · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr zero
      have sz : (x.erase e).card ≤ q := by rw [Finset.card_erase_of_mem he]; omega
      have s := ih (x.erase e) (fun f hf => inside f (Finset.mem_of_mem_erase hf)) sz
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨e,inside e he,List.mem_map.mpr ⟨x.erase e,s,Finset.insert_erase he⟩⟩

def neighbors (q : Nat) (x : EdgeSet n) : List (EdgeSet n) :=
  let ids := labels n
  let adds := bounded ids q
  let drops := bounded ids (q+1)
  adds.flatMap (fun a => drops.map (fun d => (x \ d) ∪ a))

theorem neighbors_length (q : Nat) (x : EdgeSet n) :
    (neighbors q x).length = ((labels n).length+1)^(2*q+1) := by
  unfold neighbors
  have flat := flat_length (bounded (labels n) q)
    (fun a => (bounded (labels n) (q+1)).map (fun d => (x \ d) ∪ a))
    (bounded (labels n) (q+1)).length (fun a => List.length_map _ _)
  rw [flat, bounded_length, bounded_length, ← pow_add]
  congr 1
  omega

theorem neighbor_present (q : Nat) (x a d : EdgeSet n) (ha : a.card ≤ q) (hd : d.card ≤ q+1) :
    (x \ d) ∪ a ∈ neighbors q x := by
  have all (s : EdgeSet n) : ∀ e∈s, e∈labels n := by simp [labels]
  exact List.mem_flatMap.mpr ⟨a,bounded_complete _ _ _ (all a) ha,List.mem_map.mpr
    ⟨d,bounded_complete _ _ _ (all d) hd,rfl⟩⟩

def next (q cap : Nat) (w : EdgeId n → Nat) (x : EdgeSet n) : Option (EdgeSet n) :=
  let score := profit w x
  (neighbors q x).find? (fun y => valid cap y && decide (score < profit w y))

theorem next_gain {q cap : Nat} {w : EdgeId n → Nat} {x y : EdgeSet n}
    (h : next q cap w x = some y) : Partial cap y ∧ profit w x < profit w y := by
  simpa [valid_iff] using List.find?_some h

theorem next_none {q cap : Nat} {w : EdgeId n → Nat} {x : EdgeSet n}
    (h : next q cap w x = none) : LocallyOptimal q cap w x := by
  intro a d ha hd admissible
  have m := List.find?_eq_none.mp h _ (neighbor_present q x a d ha hd)
  simpa [(valid_iff _ _).mpr admissible] using m

/-- One complete materialized neighborhood per iteration. The counter measures
generated exchanges even when the first improving exchange is found early. -/
def run (q cap : Nat) (w : EdgeId n → Nat) : Nat → EdgeSet n → EdgeSet n × Nat
  | 0,x => (x,0)
  | fuel+1,x =>
    let batch := neighbors q x
    let score := profit w x
    match batch.find? (fun y => valid cap y && decide (score < profit w y)) with
    | none => (x,batch.length)
    | some y =>
      let remaining := run q cap w fuel y
      (remaining.1,batch.length+remaining.2)

private theorem full_bound (w : EdgeId n → Nat) (x : EdgeSet n) :
    profit w x ≤ profit w Finset.univ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem run_spec (q cap : Nat) (w : EdgeId n → Nat) (fuel : Nat) (x : EdgeSet n)
    (feasible : Partial cap x) (enough : profit w Finset.univ ≤ profit w x + fuel) :
    let out := run q cap w fuel x
    Partial cap out.1 ∧ LocallyOptimal q cap w out.1 ∧
      out.2 ≤ fuel * ((labels n).length+1)^(2*q+1) := by
  induction fuel generalizing x with
  | zero =>
    refine ⟨feasible,?_,by simp [run]⟩
    intro a d _ _ _
    exact (full_bound w _).trans (by simpa using enough)
  | succ fuel ih =>
    cases h : next q cap w x with
    | none =>
      have empty := h
      unfold next at empty
      simp only [run, empty, neighbors_length]
      exact ⟨feasible,next_none h,by rw [Nat.succ_mul fuel]; omega⟩
    | some y =>
      have hy := next_gain h
      have more := ih y hy.1 (by omega)
      unfold next at h
      simp only [run, h, neighbors_length]
      refine ⟨more.1,more.2.1,?_⟩
      rw [Nat.succ_mul fuel]
      exact (Nat.add_le_add_left more.2.2 _).trans_eq (Nat.add_comm ..)

def solve (q cap : Nat) (w : EdgeId n → Nat) := run q cap w (profit w Finset.univ) ∅

theorem solve_spec (q cap : Nat) (w : EdgeId n → Nat) (W : Nat) (bound : ∀ e, w e ≤ W) :
    let out := solve q cap w
    Partial cap out.1 ∧ LocallyOptimal q cap w out.1 ∧
      out.2 ≤ (n^2*W) * (n^2+1)^(2*q+1) := by
  have base : Partial cap (∅ : EdgeSet n) := by simp [Partial]
  have result := run_spec q cap w (profit w Finset.univ) ∅ base (by simp [profit])
  have card : (Finset.univ : EdgeSet n).card ≤ n^2 := by simpa [labels] using labels_size n
  have total : profit w Finset.univ ≤ n^2*W := by
    calc
      _ ≤ ∑ _e : EdgeId n, W := Finset.sum_le_sum (fun e _ => bound e)
      _ = (Finset.univ : EdgeSet n).card * W := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card
  exact ⟨result.1, result.2.1, result.2.2.trans (Nat.mul_le_mul total
    (Nat.pow_le_pow_left (Nat.add_le_add_right (labels_size n) 1) _))⟩

end OrdinaryFactorLocalSearch
#print axioms OrdinaryFactorLocalSearch.bounded_complete
#print axioms OrdinaryFactorLocalSearch.bounded_length
#print axioms OrdinaryFactorLocalSearch.next_none
#print axioms OrdinaryFactorLocalSearch.run_spec
#print axioms OrdinaryFactorLocalSearch.solve_spec
