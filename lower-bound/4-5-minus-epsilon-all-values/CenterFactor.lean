import Std

/-! Symmetrizing a directed capacitated factor and its residual-network prices.
All costs are expressed in common integer units. The signed costs below are
scaled by two, and the stochastic matrix by 2d. -/

namespace CenterFactor

def total {V : Type} (vs : List V) (f : V → Int) : Int := (vs.map f).sum

theorem total_eq {V : Type} (vs : List V) (f g : V → Int)
    (h : ∀ i ∈ vs, f i = g i) : total vs f = total vs g :=
  congrArg List.sum (List.map_congr_left h)

theorem add_total {V : Type} (vs : List V) (f g : V → Int) :
    total vs (fun i => f i + g i) = total vs f + total vs g := by
  induction vs with
  | nil => rfl
  | cons i vs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem sub_total {V : Type} (vs : List V) (f g : V → Int) :
    total vs (fun i => f i - g i) = total vs f - total vs g := by
  induction vs with
  | nil => rfl
  | cons i vs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem mul_total {V : Type} (vs : List V) (a : Int) (f : V → Int) :
    total vs (fun i => a * f i) = a * total vs f := by
  induction vs with
  | nil => simp [total]
  | cons i vs ih => simpa only [total, List.map_cons, List.sum_cons, Int.mul_add]
      using congrArg (a * f i + ·) ih

private theorem zero_total {V : Type} (vs : List V) : total vs (fun _ => 0) = 0 := by
  induction vs with
  | nil => rfl
  | cons i vs ih => simpa [total] using ih

private theorem swap {V W : Type} (vs : List V) (ws : List W) (f : V → W → Int) :
    total vs (fun i => total ws (f i)) = total ws (fun j => total vs (fun i => f i j)) := by
  induction vs with
  | nil => exact (zero_total ws).symm
  | cons i vs ih =>
    change total ws (f i) + total vs (fun i => total ws (f i)) =
      total ws (fun j => f i j + total vs (fun i => f i j))
    rw [add_total, ih]

private theorem nonneg_total {V : Type} (vs : List V) (f : V → Int)
    (h : ∀ i ∈ vs, 0 ≤ f i) : 0 ≤ total vs f := by
  induction vs with
  | nil => exact Int.le_refl _
  | cons i vs ih => exact Int.add_nonneg (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem zero_each {V : Type} (vs : List V) (f : V → Int)
    (h : ∀ i ∈ vs, 0 ≤ f i) (hz : total vs f = 0) : ∀ i ∈ vs, f i = 0 := by
  induction vs with
  | nil => simp
  | cons i vs ih =>
    have tail (j) (hj : j ∈ vs) := h j (by simp [hj])
    have hn := nonneg_total vs f tail
    have hh := h i (by simp)
    change f i + total vs f = 0 at hz
    intro j hj
    rcases List.mem_cons.mp hj with e | e
    · subst j; omega
    · exact ih tail (by omega) j e

/-- Reduced cost of arc from the left copy of i to the right copy of j. -/
def red {V : Type} (w : V → V → Int) (left right : V → Int) (i j : V) :=
  w i j + left i - right j

/-- Twice the signed symmetric residual cost. -/
def signed {V : Type} (w : V → V → Int) (left right : V → Int) (i j : V) :=
  2 * w i j - (right i - left i) - (right j - left j)

/-- Each directed selection is zero or one and leaves each of the two copies
of every vertex with exactly d selected incidences. -/
structure Factor {V : Type} (vs : List V) (d : Int) (y : V → V → Int) : Prop where
  unit : ∀ i ∈ vs, ∀ j ∈ vs, y i j = 0 ∨ y i j = 1
  diag : ∀ i ∈ vs, y i i = 0
  row : ∀ i ∈ vs, total vs (y i) = d
  col : ∀ i ∈ vs, total vs (fun j => y j i) = d

/-- A pair of vertex price functions shifts the costs of all fixed-margin factors equally. -/
theorem factor_shift {V : Type} (vs : List V) (w : V → V → Int) (left right : V → Int)
    (d : Int) (z : V → V → Int) (row : ∀ i ∈ vs, total vs (z i) = d)
      (col : ∀ j ∈ vs, total vs (fun i => z i j) = d) :
      total vs (fun i => total vs (fun j => z i j * red w left right i j)) =
      total vs (fun i => total vs (fun j => z i j * w i j)) + total vs (fun i => left i * d) - total vs (fun j => right j * d) := by
    have ex (i j : V) : z i j * red w left right i j =
        z i j * w i j + left i * z i j - right j * z i j := by
      simp only [red, Int.mul_sub, Int.mul_add, Int.mul_comm (left i), Int.mul_comm (right j)]
    simp only [ex, sub_total, add_total, mul_total]
    rw [swap vs vs (fun i j => right j * z i j)]
    simp only [mul_total]
    rw [total_eq vs _ _ (fun i hi => congrArg (left i * ·) (row i hi)),
        total_eq vs _ _ (fun j hj => congrArg (right j * ·) (col j hj))]

private theorem transpose_cost {V : Type} (vs : List V) (d : Int)
    (y w : V → V → Int) (left right : V → Int)
    (hy : Factor vs d y) (sym : ∀ i j, w i j = w j i) :
    total vs (fun i => total vs (fun j => y j i * red w left right i j)) =
    total vs (fun i => total vs (fun j => y i j * red w left right i j)) := by
  let score (z : V → V → Int) := total vs (fun i => total vs (fun j => z i j * w i j))
  have ts : score (fun i j => y j i) = score y := by
    dsimp [score]
    rw [swap vs vs (fun i j => y j i * w i j)]
    exact total_eq vs _ _ fun i _ => total_eq vs _ _ fun j _ =>
      congrArg (y i j * ·) (sym j i)
  rw [factor_shift vs w left right d _ hy.col hy.row, factor_shift vs w left right d _ hy.row hy.col]
  change score _ + _ - _ = score _ + _ - _
  rw [ts]

/-- The selected and free arc inequalities in a residual network imply the
same inequalities after transposing the selected factor. This is the step
that makes averaging the two directed vertex prices legitimate. -/
theorem transpose_slack {V : Type} (vs : List V) (d : Int)
    (y w : V → V → Int) (left right : V → Int) (hy : Factor vs d y)
    (sym : ∀ i j, w i j = w j i)
    (arc : ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y i j = 0 → 0 ≤ red w left right i j) ∧ (y i j = 1 → red w left right i j ≤ 0)) :
    ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y j i = 0 → 0 ≤ red w left right i j) ∧ (y j i = 1 → red w left right i j ≤ 0) := by
  let gap (i j : V) := (y j i - y i j) * red w left right i j
  have pos (i) (hi : i ∈ vs) (j) (hj : j ∈ vs) : 0 ≤ gap i j := by
    by_cases h : i = j
    · subst j; simp [gap]
    · have a := arc i hi j hj h
      rcases hy.unit i hi j hj with h₁ | h₁ <;> rcases hy.unit j hj i hi with h₂ | h₂ <;>
        simp [gap, h₁, h₂] at a ⊢ <;> omega
  have sum : total vs (fun i => total vs (gap i)) = 0 := by
    have eq := transpose_cost vs d y w left right hy sym
    simp only [gap, Int.sub_mul, sub_total, eq, Int.sub_self]
  intro i hi j hj h
  have row := zero_each vs _ (fun i hi => nonneg_total vs _ (pos i hi)) sum i hi
  have zero := zero_each vs _ (pos i hi) row j hj
  have a := arc i hi j hj h
  rcases hy.unit i hi j hj with h₁ | h₁ <;> rcases hy.unit j hj i hi with h₂ | h₂ <;>
    simp [gap, h₁, h₂] at zero a ⊢ <;> omega

/-- Integral certificate for the undirected capped centering.
Divide the returned symmetric mass by 2d and use vertex price
(right i - left i)/2 in the original cost units. Diagonal cost is unused. -/
theorem symmetrize {V : Type} (vs : List V) (d : Int)
    (y w : V → V → Int) (left right : V → Int) (hy : Factor vs d y)
    (sym : ∀ i j, w i j = w j i)
    (arc : ∀ i ∈ vs, ∀ j ∈ vs, i ≠ j →
      (y i j = 0 → 0 ≤ red w left right i j) ∧ (y i j = 1 → red w left right i j ≤ 0)) :
    let a := fun i j => y i j + y j i
    (∀ i ∈ vs, a i i = 0 ∧ total vs (a i) = 2*d) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, a i j = a j i ∧ 0 ≤ a i j ∧ a i j ≤ 2 ∧
      (i ≠ j → signed w left right i j < 0 → a i j = 2) ∧
      (0 < a i j → signed w left right i j ≤ 0)) := by
  dsimp only
  constructor
  · intro i hi
    rw [hy.diag i hi, add_total, hy.row i hi, hy.col i hi]
    omega
  · intro i hi j hj
    have h₁ := hy.unit i hi j hj
    have h₂ := hy.unit j hj i hi
    refine ⟨Int.add_comm _ _, by omega, by omega, ?_, ?_⟩
    all_goals
      by_cases h : i = j
      · subst j; simp [hy.diag i hi]
      · have a := arc i hi j hj h
        have b := arc j hj i hi (Ne.symm h)
        have t := transpose_slack vs d y w left right hy sym arc
        have c := t i hi j hj h
        have e := t j hj i hi (Ne.symm h)
        have id : signed w left right i j = red w left right i j + red w left right j i := by
          simp only [signed, red, ← sym i j]; omega
        rw [id]
        omega

end CenterFactor

#print axioms CenterFactor.transpose_slack
#print axioms CenterFactor.symmetrize

#print axioms CenterFactor.total_eq

#print axioms CenterFactor.add_total

#print axioms CenterFactor.mul_total

#print axioms CenterFactor.factor_shift
