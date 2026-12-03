import Differential751Polynomial
import OrdinaryLargeFactorWork

/-! Polynomial closure for the fully materialized large-factor query and
coverage of its binary search and rounded-table lookup tariffs. -/
namespace OrdinaryLargeFactorPolynomial
open Differential751Polynomial
open OrdinaryFactorLocalComplexity (wordBudget magnitude width)
open OrdinaryFactorLocalSolver (trialBudget)
open OrdinaryFactorLocalWork (candidateBudget)
open OrdinaryLargeFactorWork (factor budget factor_spec searchRate lookupBudget)
open OrdinaryFallbackLocal (radius)
open OrdinaryMatchingRounding (precision)
open OrdinaryRoundedTableWork (getUnary prepare prepareBudget maxBudget scanBudget cellBudget roundBudget)
open OrdinaryTourBitWork (Matrix Fits)
set_option maxHeartbeats 1500000

theorem search_words : Bounded (fun n _ => wordBudget n radius (precision n)) := by
  dsimp only [wordBudget,precision,trialBudget,candidateBudget]
  checked_poly

theorem search_tariff : Bounded (fun n _ => searchRate n) := by
  dsimp only [searchRate,magnitude,lookupBudget,wordBudget,precision,trialBudget,candidateBudget]
  checked_poly

theorem rounding : Bounded (fun n B => prepareBudget n (precision n) B) := by
  dsimp only [prepareBudget,maxBudget,scanBudget,cellBudget,roundBudget,precision]
  checked_poly

theorem two_completion : Bounded OrdinaryFactorCompletionFull.twoBudget := by
  change Bounded (fun n B => OrdinaryFactorCompletionFull.twoBudget n B)
  dsimp only [OrdinaryFactorCompletionFull.twoBudget,OrdinaryFactorEdgeListBits.budget,
    OrdinaryFactorDecodeBits.insertBudget,OrdinaryFactorCompletionBits.rowsBudget,
    OrdinaryFactorCompletionBits.choiceBudget,OrdinaryFactorCompletionBits.rimBudget,
    OrdinaryCycleCutBitWork.cutBound,OrdinaryFactorCompletionFull.collectBudget]
  checked_poly

theorem one_completion : Bounded (fun n _ => OrdinaryMatchingCompletionBits.budget n) := by
  dsimp only [OrdinaryMatchingCompletionBits.budget]; checked_poly

theorem edge_list : Bounded (fun n _ => OrdinaryFactorEdgeListBits.budget n) := by
  dsimp only [OrdinaryFactorEdgeListBits.budget]; checked_poly

/-- The two variables are the city count and the maximum encoded width of a
signed input price. All constants, including the search radius, are fixed
before either input is supplied. -/
theorem bounded : Bounded OrdinaryLargeFactorWork.budget := by
  change Bounded (fun n B => budget n B)
  dsimp only [budget,prepareBudget,maxBudget,scanBudget,cellBudget,roundBudget,searchRate,magnitude,
    lookupBudget,wordBudget,precision,trialBudget,candidateBudget,OrdinaryMatchingCompletionBits.budget,
    OrdinaryFactorCompletionFull.twoBudget,OrdinaryFactorEdgeListBits.budget,
    OrdinaryFactorDecodeBits.insertBudget,OrdinaryFactorCompletionBits.rowsBudget,
    OrdinaryFactorCompletionBits.choiceBudget,OrdinaryFactorCompletionBits.rimBudget,
    OrdinaryCycleCutBitWork.cutBound,OrdinaryFactorCompletionFull.collectBudget]
  checked_poly

/-- Each search operation is charged enough both for the algorithm's
declared word width and for the actual unary-key table lookup, even when
one lookup traverses the entire materialized table. -/
theorem covers_search (n k B : Nat) (cap : k≤2) (m : Matrix) (fit : Fits m n B)
    (e : OrdinaryInitialOptimization.EdgeId n) :
    width n radius k (precision n) + (getUnary (prepare n (precision n) m).1 e).2 ≤ searchRate n := by
  have a := OrdinaryLargeFactorWork.lookup_charge n B m fit e
  have w := Nat.log2_le_self (magnitude n radius k (precision n))
  have dim : magnitude n radius k (precision n) ≤ magnitude n radius 2 (precision n) := by
    unfold magnitude; omega
  unfold searchRate width
  omega

end OrdinaryLargeFactorPolynomial
#print axioms OrdinaryLargeFactorPolynomial.bounded
#print axioms OrdinaryLargeFactorPolynomial.covers_search
