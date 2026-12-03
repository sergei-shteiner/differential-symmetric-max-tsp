import Solver
import LayerMatching

/-! Division of the capped integer edge masses by their common row sum gives
the rational probability matrix used in the short-tour construction. -/
namespace FourFifthsSolver
open Finset TourAlgorithm PathSplice
open scoped BigOperators

private theorem list_total {V : Type} [DecidableEq V] (f : V → Int)
    (xs : List V) (nd : xs.Nodup) : CenterFactor.total xs f = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp [CenterFactor.total]
  | cons x xs ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    simp [CenterFactor.total,List.toFinset_cons,Finset.sum_insert, nm] at ih ⊢
    exact ih nd

private theorem mass_sum {n d : Nat} (a : Fin n → Fin n → Int)
    (row : ∀ i, CenterFactor.total (vertices n) (a i) = 2*(d:Int)) (i : Fin n) :
    (∑ j, (a i j : ℚ)) = 2*(d:ℚ) := by
  have full : (vertices n).toFinset = univ := eq_univ_of_forall (fun j => List.mem_toFinset.mpr (vertex_mem j))
  have h := list_total (a i) (vertices n) (vertices_nodup n)
  rw [row,full] at h
  exact_mod_cast h.symm

def NormalizedShort : Prop :=
  ∀ (n L : Nat) (s : Weights) (P : Fin n → Fin n → ℚ),
    4 ≤ L → 2*L ≤ n → (∀ i j, s i j = s j i) →
    (∀ i j, 0 ≤ P i j) → (∀ i j, P i j = P j i) → (∀ i, ∑ j, P i j = 1) →
    (∀ i, P i i = 0) → (∀ i j, (L:ℚ)^5 * P i j ≤ 1/16) →
    (∀ i j, 0 < P i j → clip s i j = 0) →
    ∃ t : Tour (List.range n), (L:Int)*cycleCost s t.val ≤
      6*cycleCost (clip s) (exact (clip s) (List.range n)).val

theorem short_of_normalized (short : NormalizedShort) : ShortHypothesis := by
  intro n L d s a large hd size sym row pair
  have lp : 0 < L := by omega
  have dp : 0 < d := by rw [hd]; exact Nat.mul_pos (by decide) (Nat.pow_pos lp)
  have dp' : (0 : ℚ) < 2*(d:ℚ) := by positivity
  let P (i j : Fin n) : ℚ := (a i j : ℚ)/(2*(d:ℚ))
  refine short n L s P large (le_trans (by omega : 2*L ≤ L*2) (le_trans (Nat.mul_le_mul_left L (by omega)) size)) sym ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    exact div_nonneg (by exact_mod_cast (pair i j).2.1) dp'.le
  · intro i j
    simp only [P,(pair i j).1]
  · intro i
    simp only [P,← Finset.sum_div]
    rw [mass_sum a (fun k => (row k).2),div_self (ne_of_gt dp')]
  · intro i; simp [P,(row i).1]
  · intro i j
    have ub : (a i j : ℚ) ≤ 2 := by exact_mod_cast (pair i j).2.2.1
    have dd : (d:ℚ) = 16*(L:ℚ)^5 := by exact_mod_cast hd
    have powPos : 0 ≤ (L:ℚ)^5 := by positivity
    dsimp only [P]
    rw [← mul_div_assoc,div_le_iff₀ dp',dd]
    nlinarith [mul_nonneg (show 0 ≤ 2-(a i j : ℚ) by linarith) powPos]
  · intro i j hp
    have massPos : 0 < (a i j : ℚ) := (div_pos_iff_of_pos_right dp').mp hp
    have hs := (pair i j).2.2.2 (by exact_mod_cast massPos)
    exact max_eq_left hs

end FourFifthsSolver
#print axioms FourFifthsSolver.short_of_normalized
