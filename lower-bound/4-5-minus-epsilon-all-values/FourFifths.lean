import SolverMass
import ShortUniform
import LayerLoad

/-! The two-sided estimate on centered tours, including the finite-probability
construction, is now internal to the transfer. The ordinary approximation
guarantee is its sole algorithmic premise. -/
namespace FourFifthsSolver
open Finset TourAlgorithm PathSplice LayerMatching LayerLoad CappedShortDraw
open scoped BigOperators

theorem normalized_short : NormalizedShort := by
  classical
  intro n L s P large hn sym nn psym row diag cap support
  let g (x : Layers n L) := eligibleWeight P x
  let y (x : Layers n L) := scaledEdge (g x)
  have nonneg (x : Layers n L) (i j : Fin n) : 0 ≤ g x i j := by
    unfold g eligibleWeight
    split
    · exact mul_nonneg (Nat.cast_nonneg L) (nn i j)
    · rfl
  choose p pnn norm mar using (fun x : Layers n L => scaled_marginals (g x) (nonneg x))
  have legal (x : Layers n L) (i j : Fin n) (positive : 0 < y x i j) :
      (x i).val+1 = (x j).val ∧ clip s i j = 0 := by
    have top : 0 < g x i j := by
      change 0 < g x i j / _ at positive
      exact (div_pos_iff_of_pos_right (lt_of_lt_of_le zero_lt_one (le_max_left ..))).mp positive
    dsimp only [g,eligibleWeight] at top
    split at top
    next rise =>
      refine ⟨rise,support i j ?_⟩
      exact pos_of_mul_pos_right top (Nat.cast_nonneg L)
    next => exact False.elim (lt_irrefl _ top)
  have incidence (i : Fin n) := incident_average P nn psym row diag cap large i
  exact CappedShortUniform.short_of_incidence (by omega) hn s (fun i _ j _ => sym i j)
    y p pnn norm mar legal (fun i => (incidence i).1) (fun i => (incidence i).2)

/-- Differential guarantee for arbitrary signed symmetric integer weights.
The computable solver uses only the supplied ordinary nonnegative solver,
the bit-scaled capped-factor algorithm and deterministic two-edge repairs. -/
theorem four_fifths_minus_epsilon (a b : Nat) (strict : 5*a < 4*b)
    (ordinary : Ordinary) (ho : OrdinaryGuarantee ordinary) (n : Nat) (w : Weights)
    (sym : ∀ i j, w i j = w j i) :
    (a:Int)*cycleCost w (exact w (List.range n)).val +
      ((b:Int)-a)*cycleCost w (low w (List.range n)).val ≤
      (b:Int)*cycleCost w (solveWithOrdinary b ordinary n w).val :=
  fixed_target a b strict cappedCenter ordinary cappedCenter_correct ho
    (short_of_normalized normalized_short) n w sym

end FourFifthsSolver
#print axioms FourFifthsSolver.normalized_short
#print axioms FourFifthsSolver.four_fifths_minus_epsilon
