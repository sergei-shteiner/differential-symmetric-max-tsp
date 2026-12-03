import FourFifths
import Complexity
import RationalInput
import Mathlib.Data.Real.Archimedean

/-! Public transfer theorem for exact rational inputs. See OrdinaryGuarantee for
the published, ordinary nonnegative problem supplied to the reduction. -/
namespace DifferentialMaxTSP
open FourFifthsSolver RationalInput TourAlgorithm

/-- One deterministic transformation of an ordinary solver for each fixed target.
The large-instance branch never computes an extremal tour. -/
def solveRational (precisionDen : Nat) (ordinary : Ordinary) {n : Nat}
    (w : Instance n) : Tour (List.range n) :=
  let d := denominator w
  solveWithOrdinary precisionDen ordinary n (integerEdge w d)

/-- Differential guarantee for a concrete Hamiltonian tour for every a/b < 4/5. -/
theorem rational_transfer (a b : Nat) (strict : 5*a < 4*b)
    (ordinary : Ordinary) (ho : OrdinaryGuarantee ordinary) {n : Nat}
    (w : Instance n) (sym : ∀ i j, w i j = w j i) :
    score w (shortest w).val + (a : ℚ)/b * (score w (longest w).val - score w (shortest w).val)
      ≤ score w (solveRational b ordinary w).val := by
  apply lift_ratio w _ a b (by omega)
  exact four_fifths_minus_epsilon a b strict ordinary ho n _ (symmetry w sym _)

/-- A positive epsilon above 4/5 gives the trivial lower bound. Parameterizing
by the reduced denominator of max(0,4/5-epsilon) covers that case as well. -/
def target (ε : ℚ) := max 0 (4/5 - ε)
def approximate (ε : ℚ) (ordinary : Ordinary) {n : Nat} (w : Instance n) :=
  solveRational (target ε).den ordinary w

/-- Every positive rational epsilon, allowing negative, zero and tied tour
scores. The only algorithmic hypothesis is the ordinary four-fifths guarantee. -/
theorem four_fifths_minus_epsilon (ε : ℚ) (positive : 0 < ε)
    (ordinary : Ordinary) (ho : OrdinaryGuarantee ordinary) {n : Nat}
    (w : Instance n) (sym : ∀ i j, w i j = w j i) :
    score w (shortest w).val + (4/5-ε)*(score w (longest w).val - score w (shortest w).val)
      ≤ score w (approximate ε ordinary w).val := by
  let r := target ε
  have rn : 0 ≤ r := le_max_left ..
  have lt : r < 4/5 := max_lt (by norm_num) (by linarith)
  have dp : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have q := Rat.num_div_den r
  have num : (r.num : ℚ) = r * (r.den : ℚ) := (div_eq_iff dp.ne').mp q
  have nz : 0 ≤ r.num := by exact_mod_cast (show (0 : ℚ) ≤ r.num by rw [num]; exact mul_nonneg rn dp.le)
  have numer : (r.num.toNat : ℚ) = (r.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg nz
  have fr : (r.num.toNat : ℚ)/r.den = r := by rw [numer,q]
  have strict : 5*r.num.toNat < 4*r.den := by
    have := mul_lt_mul_of_pos_right lt dp
    exact_mod_cast (show (5 : ℚ)*r.num.toNat < 4*r.den by rw [numer,num]; linarith)
  have h := rational_transfer r.num.toNat r.den strict ordinary ho w sym
  rw [fr] at h
  have endpoints := (extrema w (longest w)).1
  have monotone := mul_le_mul_of_nonneg_right (show 4/5-ε ≤ r from le_max_right ..)
    (sub_nonneg.mpr endpoints)
  exact (add_le_add_left monotone _).trans h

/-- The precision can also be specified as a real tolerance. One rational
setting is chosen before the ordinary solver, the number of cities or the
input matrix are supplied. -/
theorem real_tolerance (ε : ℝ) (positive : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < ε ∧
      ∀ (ordinary : Ordinary) (_ : OrdinaryGuarantee ordinary) {n : Nat}
        (w : Instance n) (_ : ∀ i j, w i j = w j i),
        (score w (shortest w).val : ℝ) + (4/5-ε)*
          ((score w (longest w).val : ℝ) - (score w (shortest w).val : ℝ))
          ≤ (score w (approximate δ ordinary w).val : ℝ) := by
  obtain ⟨δ, dp, de⟩ := exists_rat_btwn positive
  have dq : (0 : ℚ) < δ := by exact_mod_cast dp
  refine ⟨δ,dq,de,?_⟩
  intro ordinary ho n w sym
  have h := four_fifths_minus_epsilon δ dq ordinary ho w sym
  have r : (score w (shortest w).val : ℝ) + (4/5 - (δ : ℝ))*
      ((score w (longest w).val : ℝ) - (score w (shortest w).val : ℝ))
      ≤ (score w (approximate δ ordinary w).val : ℝ) := by
    have cast := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at cast
    exact cast
  have range : (score w (shortest w).val : ℝ) ≤ (score w (longest w).val : ℝ) := by
    exact_mod_cast (extrema w (longest w)).1
  apply le_trans _ r
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr range)) _

/-- The measured execution returns the certified tour. The polynomial
counts generated words, ordinary calls, query bits, centering operations
and repair price reads. It counts an ordinary call as one request. -/
theorem scored_run (ε : ℚ) (positive : 0 < ε) (ordinary : Ordinary) (ho : OrdinaryGuarantee ordinary)
    {n : Nat} (w : Instance n) (sym : ∀ i j, w i j = w j i) :
    let b := (target ε).den
    let prep := TransferComplexity.prepare b n (integerEdge w (denominator w))
    let run := TransferComplexity.evaluate ordinary prep.1
    score w (shortest w).val + (4/5-ε)*(score w (longest w).val - score w (shortest w).val)
      ≤ score w run.answer.val ∧
    run.words + run.calls + TransferComplexity.queryBits prep.1 + (prep.2 + run.repairReads) ≤
      cutoff b ^ cutoff b + 100*(capacity b+1)*(TransferBitBounds.inputBits w+1)^5 := by
  refine ⟨?_,TransferComplexity.fixed_target_polynomial w _ ordinary⟩
  dsimp only
  rw [TransferComplexity.prepare_agrees,TransferComplexity.evaluation_returns]
  exact four_fifths_minus_epsilon ε positive ordinary ho w sym

end DifferentialMaxTSP
#print axioms DifferentialMaxTSP.rational_transfer
#print axioms DifferentialMaxTSP.four_fifths_minus_epsilon

#print axioms DifferentialMaxTSP.real_tolerance
#print axioms DifferentialMaxTSP.scored_run
