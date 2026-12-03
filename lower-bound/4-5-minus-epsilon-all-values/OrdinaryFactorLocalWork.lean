import OrdinaryFactorLocalSearch

/-! A list evaluator for one bounded exchange. The alphabet contains original
edge IDs, each storing its two vertex numbers. A step is a word operation
(inspect or construct a list cell, compare words, add, branch, or access an
indexed input price). The counters conservatively charge the straight-line
code in each equation. Counter arithmetic is instrumentation. -/

namespace OrdinaryFactorLocalWork
open OrdinaryFactorLocalSearch OrdinaryInitialOptimization OrdinaryDual
open scoped BigOperators
open private listSum from OrdinaryInitialOptimizationFactor
variable {n : Nat}
abbrev Counted (α : Type) := α × Nat

def member (e : EdgeId n) : List (EdgeId n) → Counted Bool
  | [] => (false,1)
  | a::as =>
    if e=a then (true,8) else
      let tail := member e as
      (tail.1,8+tail.2)

theorem member_value (e : EdgeId n) (xs : List (EdgeId n)) :
    (member e xs).1 = decide (e∈xs) := by
  induction xs with
  | nil => simp [member]
  | cons a xs ih => by_cases h : e=a <;> simp [member,h,ih]

theorem member_cost (e : EdgeId n) (xs : List (EdgeId n)) :
    (member e xs).2 ≤ 8*xs.length+1 := by
  induction xs with
  | nil => simp [member]
  | cons a xs ih =>
    simp only [member, List.length_cons, Nat.mul_succ]
    split <;> omega

/-- Scan each edge ID once; every accepted edge is emitted only once. -/
def applyMove (x a d : List (EdgeId n)) : List (EdgeId n) → Counted (List (EdgeId n))
  | [] => ([],1)
  | e::es =>
    let add := member e a
    let drop := member e d
    let old := member e x
    let tail := applyMove x a d es
    (if add.1 || (old.1 && !drop.1) then e::tail.1 else tail.1,
      8+add.2+drop.2+old.2+tail.2)

def keep (x a d : List (EdgeId n)) (e : EdgeId n) :=
  decide (e∈a ∨ e∈x ∧ e∉d)

theorem move_value (x a d ids : List (EdgeId n)) :
    (applyMove x a d ids).1 = ids.filter (keep x a d) := by
  induction ids with
  | nil => rfl
  | cons e es ih =>
    simp only [applyMove, member_value, List.filter_cons, keep, ih, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]

theorem move_cost (x a d ids : List (EdgeId n)) :
    (applyMove x a d ids).2 ≤ ids.length*(11+8*(x.length+a.length+d.length))+1 := by
  induction ids with
  | nil => simp [applyMove]
  | cons e es ih =>
    have u := member_cost e a
    have v := member_cost e d
    have z := member_cost e x
    simp only [applyMove, List.length_cons]
    rw [Nat.succ_mul es.length]
    have base : 8*(x.length+a.length+d.length) = 8*x.length+8*a.length+8*d.length := by ring
    omega

/-- Evaluate an additive statistic with a fixed word tariff per edge. -/
def tally (f : EdgeId n → Nat) (rate : Nat) : List (EdgeId n) → Counted Nat
  | [] => (0,1)
  | e::es =>
    let val := f e
    let tail := tally f rate es
    (val+tail.1,rate+tail.2)

theorem tally_spec (f : EdgeId n → Nat) (r : Nat) (es : List (EdgeId n)) :
    tally f r es = ((es.map f).sum, r*es.length+1) := by
  induction es with
  | nil => simp [tally]
  | cons e es ih =>
    simp only [tally, ih, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    congr 1
    omega

/-- Test all vertices. No early stop is required for the resource bound. -/
def checkDegrees (cap : Nat) (es : List (EdgeId n)) : List (Fin n) → Counted Bool
  | [] => (true,1)
  | v::vs =>
    let d := tally (degreeAt (complete n) v) 12 es
    let tail := checkDegrees cap es vs
    (decide (d.1 ≤ cap) && tail.1, 5+d.2+tail.2)

theorem degrees_spec (cap : Nat) (es : List (EdgeId n)) (vs : List (Fin n)) :
    checkDegrees cap es vs =
      (vs.all (fun v => decide ((es.map (degreeAt (complete n) v)).sum ≤ cap)),
        vs.length*(6+12*es.length)+1) := by
  induction vs with
  | nil => simp [checkDegrees]
  | cons v vs ih =>
    simp only [checkDegrees, tally_spec, ih, List.all_cons, List.length_cons, Nat.succ_mul]
    congr 1
    omega


/-- Materialize k vertex indices, in reverse order. A proof that the next
index is valid is erased. Six word operations per element cover the loop
test, index increment/decrement, cons and control. -/
def vertices (n : Nat) : (k : Nat) → k ≤ n → Counted (List (Fin n))
  | 0,_ => ([],1)
  | k+1,h =>
    let t := vertices n k (by omega)
    (⟨k,by omega⟩ :: t.1,t.2+6)

theorem vertex_list (k n : Nat) (h : k≤n) :
    (vertices n k h).1.Nodup ∧ (vertices n k h).1.length = k ∧
    (vertices n k h).2=6*k+1 ∧ ∀v : Fin n, v∈(vertices n k h).1 ↔ v.val<k := by
  induction k with
  | zero => simp [vertices]
  | succ k ih =>
    obtain ⟨unique,sz,work,mem⟩ := ih (by omega)
    simp only [vertices,List.nodup_cons,List.length_cons,sz,work,List.mem_cons,mem]
    refine ⟨⟨by simp [mem],unique⟩,trivial,by omega,?_⟩
    intro v
    constructor
    · rintro (eq|lt)
      · cases eq; exact Nat.lt_succ_self _
      · omega
    · intro lt
      by_cases last : v.val=k
      · exact Or.inl (Fin.ext last)
      · exact Or.inr (by omega)

/-- Evaluate the exchanged state directly from its edge alphabet, the
currently selected edges and the two bounded edit tuples. -/
def candidate (cap : Nat) (w : EdgeId n → Nat) (x a d ids : List (EdgeId n)) :
    Counted (List (EdgeId n) × Bool × Nat) :=
  let y := applyMove x a d ids
  let cities := vertices n n le_rfl
  let ok := checkDegrees cap y.1 cities.1
  let price := tally w 5 y.1
  ((y.1,ok.1,price.1),4+y.2+cities.2+ok.2+price.2)

theorem candidate_value (cap : Nat) (w : EdgeId n → Nat) (x a d ids : List (EdgeId n))
    (unique : ids.Nodup) (all : ∀ e : EdgeId n, e ∈ ids) :
    let out := (candidate cap w x a d ids).1
    out.1.Nodup ∧ out.1.toFinset = (x.toFinset \ d.toFinset) ∪ a.toFinset ∧
      (out.2.1=true ↔ Partial cap out.1.toFinset) ∧ out.2.2=profit w out.1.toFinset := by
  let y := ids.filter (keep x a d)
  have no : y.Nodup := unique.filter _
  simp only [candidate, move_value, degrees_spec, tally_spec]
  refine ⟨no,?_,?_,listSum _ _ no⟩
  · ext e
    simp [keep, all, or_comm]
  · change ((vertices n n le_rfl).1.all _ = true ↔ Partial cap y.toFinset)
    have mem (v : Fin n) : v ∈ (vertices n n le_rfl).1 := ((vertex_list n n le_rfl).2.2.2 v).mpr v.isLt
    simp [Partial, listSum _ _ no, mem]

def candidateBudget (n m X A D : Nat) :=
  8+6*n+m*(11+8*(X+A+D))+n*(6+12*m)+5*m

/-- Explicit primitive word bound for a candidate, including all membership
checks, rebuilding the list, summing prices and testing degrees. -/
theorem candidate_cost (cap : Nat) (w : EdgeId n → Nat) (x a d ids : List (EdgeId n)) :
    (candidate cap w x a d ids).2 ≤ candidateBudget n ids.length x.length a.length d.length := by
  have move := move_cost x a d ids
  have len : (applyMove x a d ids).1.length ≤ ids.length := by
    rw [move_value]
    exact List.length_filter_le ..
  have degree := Nat.mul_le_mul_left n (Nat.add_le_add_left (Nat.mul_le_mul_left 12 len) 6)
  have price := Nat.mul_le_mul_left 5 len
  obtain ⟨_,sz,work,_⟩ := vertex_list n n le_rfl
  simp only [candidate, degrees_spec, tally_spec, sz, work, candidateBudget]
  omega

/-- Every intermediate partial sum fits the same magnitude bound as the
whole alphabet. This applies to the tails recursively evaluated by tally. -/
theorem tally_magnitude (f : EdgeId n → Nat) (r W : Nat) (bound : ∀e, f e ≤ W)
    (es : List (EdgeId n)) :
    (tally f r es).1 ≤ es.length*W := by
  induction es with
  | nil => simp [tally]
  | cons e es ih =>
    simp only [tally, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (bound e) ih).trans_eq (Nat.add_comm ..)

end OrdinaryFactorLocalWork
#print axioms OrdinaryFactorLocalWork.candidate_value
#print axioms OrdinaryFactorLocalWork.candidate_cost
#print axioms OrdinaryFactorLocalWork.tally_magnitude
