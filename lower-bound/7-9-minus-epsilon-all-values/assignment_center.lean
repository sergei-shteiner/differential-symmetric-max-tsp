import DifferentialTSP

namespace AssignmentCenter
open DifferentialTSP
variable {V : Type}

def total (f : V → Int) : List V → Int := vertexSum f

theorem map_total (f : V → Int) (g : V → V) (xs : List V) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [total, vertexSum] using ih

theorem total_nonneg (f : V → Int) (xs : List V) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total f xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := ih (fun u hu => h u (by simp [hu]))
    change 0 ≤ f x + total f xs
    omega

theorem terms_zero (f : V → Int) (xs : List V) (h : ∀ x ∈ xs, 0 ≤ f x)
    (sum_zero : total f xs = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x (by simp)
    have tail := fun u hu => h u (List.mem_cons_of_mem x hu)
    have pos := total_nonneg f xs tail
    change f x + total f xs = 0 at sum_zero
    intro u hu
    rcases List.mem_cons.mp hu with heq | hmem
    · subst u; omega
    · exact ih tail (by omega) u hmem

/-- Doubled residuals permit half-integral symmetric potentials. -/
def residual (w : V → V → Int) (u v : V → Int) (x y : V) :=
  2*w x y - (u x + v x) - (u y + v y)

theorem residual_sum (w : V → V → Int) (u v : V → Int) (d : V → V) (xs : List V) :
    total (fun x => residual w u v x (d x)) xs =
      2 * total (fun x => w x (d x)) xs -
        total u xs - total v xs - total (fun x => u (d x)) xs -
        total (fun x => v (d x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change residual w u v x (d x) + total _ xs = _
    rw [ih]
    simp only [total, vertexSum, residual]
    omega

/-- A feasible dual and a derangement attaining its value certify every
    off-diagonal reduced cost and the entire zero derangement. -/
theorem zero_derangement {w : V → V → Int} {u v : V → Int} {d : V → V} {xs : List V}
    (symm : ∀ x y, w x y = w y x)
    (dual : ∀ x y, x ≠ y → u x + v y ≤ w x y)
    (perm : (xs.map d).Perm xs) (derange : ∀ x ∈ xs, x ≠ d x)
    (attains : total (fun x => w x (d x)) xs = total u xs + total v xs) :
    (∀ x y, x ≠ y → 0 ≤ residual w u v x y) ∧
    (∀ x ∈ xs, residual w u v x (d x) = 0) := by
  have feasible (x y : V) (ne : x ≠ y) : 0 ≤ residual w u v x y := by
    have a := dual x y ne
    have b := dual y x (Ne.symm ne)
    rw [← symm x y] at b
    unfold residual; omega
  refine ⟨feasible, terms_zero _ xs (fun x hx => feasible x (d x) (derange x hx)) ?_⟩
  have sums (f : V → Int) : total (fun x => f (d x)) xs = total f xs := by
    rw [← map_total]
    exact vertexSum_perm f perm
  rw [residual_sum, sums u, sums v, attains]
  omega

theorem double_walk (w : V → V → Int) (depot : V) (vs : List V) (last : V) :
    walkCost (fun x y => 2*w x y) last depot vs = 2*walkCost w last depot vs := by
  induction vs generalizing last with
  | nil => rfl
  | cons x xs ih => simp only [walkCost, ih]; omega

theorem residual_tour (w : V → V → Int) (u v : V → Int) (depot : V)
    {stops : List V} (tour : Tour stops) :
    tourCost (residual w u v) depot tour =
      2*tourCost w depot tour - baseline (fun x => u x+v x) depot stops := by
  change tourCost (shifted (fun x y => 2*w x y) (fun x => u x+v x)) depot tour = _
  rw [shift_tour]
  simp only [tourCost, double_walk]

theorem restore77 (w : V → V → Int) (u v : V → Int) (depot : V) {stops : List V}
    (lo hi out : Tour stops)
    (h : 77*tourCost (residual w u v) depot hi + 23*tourCost (residual w u v) depot lo
      ≤ 100*tourCost (residual w u v) depot out) :
    77*tourCost w depot hi + 23*tourCost w depot lo ≤ 100*tourCost w depot out := by
  simp only [residual_tour] at h
  omega

end AssignmentCenter
