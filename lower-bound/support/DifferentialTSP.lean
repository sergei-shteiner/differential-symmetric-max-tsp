import Std

/-!
Differential approximation for maximum-weight symmetric TSP.
All arithmetic is integral. Rational weights and potentials can be scaled by a
common positive denominator. The 4/5 standard Max-TSP algorithm is an explicit
hypothesis. The bounds below do not assert a polynomial-time improvement on all
inputs.
-/

namespace DifferentialTSP

variable {V : Type}

/-- A tour starts at a depot, visits all listed stops in some order, and returns
to the depot. For an ordinary TSP instance, the depot and stops are distinct and
there are at least three vertices. The algebra also holds without these
conditions. Undirected costs are the special case of symmetric `w`. -/
structure Tour (stops : List V) where
  order : List V
  covers : order.Perm stops

def walkCost (w : V → V → Int) (last depot : V) : List V → Int
  | [] => w last depot
  | v :: rest => w last v + walkCost w v depot rest

def tourCost (w : V → V → Int) (depot : V) {stops : List V}
    (t : Tour stops) : Int :=
  walkCost w depot depot t.order

def shifted (w : V → V → Int) (p : V → Int) (x y : V) : Int :=
  w x y - p x - p y

def vertexSum (p : V → Int) : List V → Int
  | [] => 0
  | v :: rest => p v + vertexSum p rest

theorem vertexSum_perm (p : V → Int) {xs ys : List V} (h : xs.Perm ys) :
    vertexSum p xs = vertexSum p ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [vertexSum, ih]
  | swap => simp only [vertexSum]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem shift_walk (w : V → V → Int) (p : V → Int)
    (depot : V) (vs : List V) (last : V) :
    walkCost (shifted w p) last depot vs =
      walkCost w last depot vs - p last - p depot - 2 * vertexSum p vs := by
  induction vs generalizing last with
  | nil => simp [walkCost, shifted, vertexSum]
  | cons v rest ih =>
    simp only [walkCost, vertexSum, shifted, ih]
    omega

def baseline (p : V → Int) (depot : V) (stops : List V) : Int :=
  2 * (p depot + vertexSum p stops)

/-- Every tour loses exactly the same amount under a vertex-potential shift. -/
theorem shift_tour (w : V → V → Int) (p : V → Int)
    (depot : V) {stops : List V} (t : Tour stops) :
    tourCost (shifted w p) depot t =
      tourCost w depot t - baseline p depot stops := by
  unfold tourCost baseline
  rw [shift_walk, vertexSum_perm p t.covers]
  omega

/-- Cross multiplication avoids division when all tours have the same length. -/
def FourFifths (lo hi out : Int) : Prop := 4 * (hi - lo) ≤ 5 * (out - lo)

/-- Convert the standard four-fifths bound on residual weights into a
differential bound. The loss in the numerator is exactly the lower-bound
gap `lo - b`. -/
theorem shifted_guarantee {lo hi out b : Int}
    (h : 4 * (hi - b) ≤ 5 * (out - b)) :
    4 * (hi - lo) - (lo - b) ≤ 5 * (out - lo) := by omega

/-- A residual optimum gap of less than one quarter of the tour range gives a
strict improvement on three quarters. Strict inequalities rule out zero range. -/
theorem improves_three_quarters {lo hi out b : Int}
    (h : 4 * (hi - b) ≤ 5 * (out - b))
    (gap : 4 * (lo - b) < hi - lo) :
    3 * (hi - lo) < 4 * (out - lo) := by omega

/-- An exact baseline at a shortest tour gives the full 4/5 differential bound. -/
theorem exact_shift {lo hi out b : Int} (exactBaseline : b = lo)
    (h : 4 * (hi - b) ≤ 5 * (out - b)) : FourFifths lo hi out := by
  simpa [FourFifths, exactBaseline] using h

/-- Route-level corollary. A minimum tour attaining the potential bound and a
standard 4/5 solution on residual weights imply the claimed differential ratio.
`best` can be instantiated with a maximum tour. -/
theorem tight_baseline_tour {w : V → V → Int} {p : V → Int} {depot : V}
    {stops : List V} {short best out : Tour stops}
    (hshort : tourCost w depot short = baseline p depot stops)
    (hstd : 4 * tourCost (shifted w p) depot best ≤
      5 * tourCost (shifted w p) depot out) :
    FourFifths (tourCost w depot short) (tourCost w depot best)
      (tourCost w depot out) := by
  rw [shift_tour, shift_tour] at hstd
  exact exact_shift hshort.symm hstd

/-- The length of any short witness is an upper bound on the minimum. Together
with an upper bound on the maximum it suffices to certify an observed output. -/
theorem witness_certificate {lo hi out short upper : Int}
    (hshort : lo ≤ short) (hupper : hi ≤ upper)
    (cert : 4 * upper + short ≤ 5 * out) : FourFifths lo hi out := by
  unfold FourFifths
  omega

end DifferentialTSP
