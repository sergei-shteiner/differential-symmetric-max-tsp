import CenterOptimal

/-! Complexity of minimum-cost factor optimization by binary cost scaling.
One round lifts costs from w to 2w+b with b a bit. At most nd improving
cycle cancellations suffice, regardless of the magnitudes of w. -/
namespace CenterScaling

open CenterFactor CenterDistances CenterOptimal

variable {V : Type} [DecidableEq V]

abbrev Optimal (vs : List V) (w y : V → V → Int) (d : Int) :=
  ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z

private theorem sum_le {T : Type} (xs : List T) (f g : T → Int)
    (le : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih => exact Int.add_le_add (le _ (by simp)) (ih (fun j hj => le j (by simp [hj])))

private theorem sum_constant {T : Type} (xs : List T) (c : Int) :
    total xs (fun _ => c) = (xs.length : Int)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change c + total xs _ = ((xs.length + 1 : Nat) : Int) * c
    rw [ih,Int.natCast_add,Int.add_mul]; simp [Int.add_comm]

omit [DecidableEq V] in
/-- At a lifted bit, every feasible factor has bit cost between zero and nd. -/
theorem bit_cost (vs : List V) (b y : V → V → Int) (d : Int) (hy : Factor vs d y)
    (bit : ∀ i ∈ vs, ∀ j ∈ vs, b i j = 0 ∨ b i j = 1) :
    0 ≤ objective vs b y ∧ objective vs b y ≤ (vs.length : Int)*d := by
  have lower : total vs (fun i => total vs (fun j => 0)) ≤ objective vs b y := by
    apply sum_le; intro i hi; apply sum_le; intro j hj
    rcases bit i hi j hj with a | a <;> rcases hy.unit i hi j hj with c | c <;> simp [a,c]
  have upper : objective vs b y ≤ total vs (fun i => total vs (y i)) := by
    apply sum_le; intro i hi; apply sum_le; intro j hj
    rcases bit i hi j hj with a | a <;> rcases hy.unit i hi j hj with c | c <;> simp [a,c]
  rw [total_eq vs _ _ hy.row,sum_constant] at upper
  simpa only [sum_constant,Int.mul_zero] using And.intro lower upper

omit [DecidableEq V] in
/-- Cost lifting bounds the gap to *every* feasible competitor. -/
theorem lift_gap (vs : List V) (w b y : V → V → Int) (d : Int) (fy : Factor vs d y)
    (opt : Optimal vs w y d) (bit : ∀ i ∈ vs, ∀ j ∈ vs, b i j = 0 ∨ b i j = 1)
    (z : V → V → Int) (fz : Factor vs d z) :
    let next := fun i j => 2 * w i j + b i j
    objective vs next y ≤ objective vs next z + (vs.length : Int) * d := by
  let next := fun i j => 2 * w i j + b i j
  have ex (t : V → V → Int) :
      objective vs next t = 2 * objective vs w t + objective vs b t := by
    simp only [objective,next,Int.add_mul,Int.mul_assoc,add_total,mul_total]
  have yb := (bit_cost vs b y d fy bit).2
  have zb := (bit_cost vs b z d fz bit).1
  have better := opt z fz
  change objective vs next y ≤ objective vs next z + _
  rw [ex,ex]; omega

structure Cycle (y w : V → V → Int) where
  start : Node V
  interior : List (Node V)
  simple : (start :: interior).Nodup
  allowed : valid (arc y) start (interior ++ [start])
  improves : cost (edgePrice w) start (interior ++ [start]) < 0

/-- The scan result carries the data used on either branch. -/
inductive Decision (y w : V → V → Int) where
  | done (no : NoNegativeCycle (arc y) (edgePrice w))
  | improve (cycle : Cycle y w)

/-- Bounded strictly improving cancellations. A materialized factor table
can be substituted for a function between steps without changing entries. -/
def cancel (scan : (y w : V → V → Int) → Decision y w) (w : V → V → Int) :
    Nat → (V → V → Int) → (V → V → Int)
  | 0, y => y
  | k+1, y =>
    match scan y w with
    | .done _ => y
    | .improve c => cancel scan w k (toggle y c.start c.interior)

theorem cancel_correct (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (scan : (y w : V → V → Int) → Decision y w) (w y : V → V → Int) (d : Int)
    (k : Nat) (fy : Factor vs d y)
    (gap : ∀ z, Factor vs d z → objective vs w y ≤ objective vs w z + (k : Int)) :
    Factor vs d (cancel scan w k y) ∧ Optimal vs w (cancel scan w k y) d := by
  induction k generalizing y with
  | zero =>
    exact ⟨fy,fun z hz => by simpa [cancel] using gap z hz⟩
  | succ k ih =>
    cases h : scan y w with
    | done no =>
      obtain ⟨l,r,pr⟩ := prices_from_cycles vs w y no
      simpa only [cancel,h] using And.intro fy (price_optimal vs w y d fy l r pr)
    | improve c =>
      obtain ⟨fz,eq⟩ := toggle_cycle vs nd all w y d fy c.start c.interior c.simple c.allowed
      have g (a) (ha : Factor vs d a) : objective vs w (toggle y c.start c.interior) ≤
          objective vs w a + (k : Int) := by
        have := gap a ha
        have := c.improves
        omega
      simpa only [cancel,h] using ih _ fz g

/-- At most n*d calls to the cycle-detection subroutine suffice per new bit. -/
theorem bit_round (vs : List V) (nd : vs.Nodup) (all : ∀ i, i ∈ vs)
    (scan : (y w : V → V → Int) → Decision y w) (w b y : V → V → Int) (d : Nat)
    (fy : Factor vs (d : Int) y) (opt : Optimal vs w y (d : Int))
    (bit : ∀ i ∈ vs, ∀ j ∈ vs, b i j = 0 ∨ b i j = 1) :
    let next := fun i j => 2 * w i j + b i j
    let out := cancel scan next (vs.length*d) y
    Factor vs (d : Int) out ∧ Optimal vs next out (d : Int) := by
  apply cancel_correct vs nd all
  · exact fy
  · intro z fz; simpa only [Int.natCast_mul] using lift_gap vs w b y _ fy opt bit z fz

end CenterScaling

#print axioms CenterScaling.bit_cost
#print axioms CenterScaling.lift_gap
#print axioms CenterScaling.cancel_correct
#print axioms CenterScaling.bit_round
