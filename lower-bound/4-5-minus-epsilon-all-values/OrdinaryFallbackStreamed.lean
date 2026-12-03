import OrdinaryFallbackLocal
import OrdinaryFactorLocalComplexity
import OrdinaryFactorCompletionWork

/-! Differential quality for the streamed local search with its own
transitions and its own tie choices. Each large factor call shares a
single search run between the returned edge set and its work counter. -/
namespace OrdinaryFallbackStreamed
open OrdinaryFactorLocalSearch OrdinaryInitialOptimization OrdinaryTransferFactors
open OrdinaryFallbackLocal (radius roundedEdge SearchCorrect withSearch approximateWith exchange_bound)
open OrdinaryFactorLocalComplexity (selected selected_spec)
open OrdinaryFactorCompletionWork (one one_spec two two_spec completionBound)
open TourAlgorithm RationalInput OrdinaryFallbackApproximate
open private rounded_bound from OrdinaryFallbackLocal

private def search : OrdinaryFallbackLocal.PartialSearch := fun _ k u => selected radius k u

private theorem correct : SearchCorrect search := fun _ k u _ => selected_spec radius k u

/-- The factor solver can choose a different terminal point from the materialized
neighborhood algorithm. Both satisfy the same proven local comparison. -/
def backend : Backend := fun n k w => if k=1 ∨ k=2 then withSearch search n k w else ∅

theorem approximate : ApproxFactors backend := by
  intro n k w hn he hk sym nn
  simpa only [backend,if_pos hk] using approximateWith search correct exchange_bound n k w hn he hk sym nn

theorem seventy_five_point_one {n : Nat} (w : Instance n) (sym : ∀ i j,w i j=w j i) :
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val - score w (shortest w).val) ≤
      score w (DifferentialMaxTSP.solveRational (1000*10000)
        (OrdinaryTransferFallback.solverAt 100 backend) w).val :=
  differential backend approximate w sym

/-- The measured search and the resulting Finset share the returned list;
its duplicate-freeness proof carries no executable membership scan. -/
private def shared {n : Nat} (cap : Nat) (u : EdgeId n → Nat) : EdgeSet n × Nat :=
  let out := OrdinaryFactorLocalComplexity.solve radius cap u
  let valid := (OrdinaryFactorLocalComplexity.solve_spec radius cap u (profit u Finset.univ) (by
    intro e; exact Finset.single_le_sum (fun i (_ : i∈(Finset.univ : Finset (EdgeId n))) => Nat.zero_le (u i)) (Finset.mem_univ e))).1.1
  (⟨out.1.1,valid⟩,out.2)

/-- `u` can be implemented by the rounded input table. If a lookup takes
at most `tariff` word operations, charging all streamed search operations
that tariff covers the table lookup overhead as well. The other summand is
the measured number of completion inspections. -/
def measuredWith (n k : Nat) (w : Weights) (u : EdgeId n → Nat) (tariff : Nat) : EdgeSet n × Nat :=
  if k=1 ∨ k=2 then
    if n<radius then (reference n k w,2^(labels n).length) else
    let z := shared k u
    let t := if k=1 then one n z.1 else two n w z.1
    (t.1,z.2*tariff+t.2)
  else (∅,0)

def budget (n tariff : Nat) :=
  2^(radius^2) + OrdinaryFactorLocalComplexity.wordBudget n radius (OrdinaryMatchingRounding.precision n)*tariff + completionBound n

private theorem initial_cost {m b : Nat} (x y : Nat) (h : m≤b) : 2^m ≤ 2^b+x+y :=
  ((Nat.pow_le_pow_right (by decide : 0<2) h).trans (Nat.le_add_right (2^b) x)).trans (Nat.le_add_right _ y)

theorem factor_spec (n k : Nat) (w : Weights) (u : EdgeId n → Nat) (agree : ∀e,u e=roundedEdge w e) (tariff : Nat) :
    (measuredWith n k w u tariff).1 = backend n k w ∧ (measuredWith n k w u tariff).2 ≤ budget n tariff := by
  obtain rfl : u=roundedEdge w := funext agree
  by_cases hk : k=1 ∨ k=2
  · simp only [measuredWith,backend,dif_pos hk,if_pos hk,withSearch]
    by_cases small : n<radius
    · simp only [if_pos small]
      have ex := (labels_size n).trans (Nat.pow_le_pow_left small.le 2)
      exact ⟨True.intro,initial_cost _ _ ex⟩
    · simp only [if_neg small]
      have h := OrdinaryFactorLocalComplexity.solve_spec radius k (roundedEdge (n:=n) w)
        (OrdinaryMatchingRounding.precision n) (rounded_bound w)
      let z := shared k (roundedEdge (n:=n) w)
      have ans : z.1 = search n k (roundedEdge (n:=n) w) := rfl
      have cost : z.2*tariff ≤ OrdinaryFactorLocalComplexity.wordBudget n radius (OrdinaryMatchingRounding.precision n)*tariff :=
        Nat.mul_le_mul_right _ h.2.2
      have finish : (if k=1 then one n z.1 else two n w z.1).1 =
          (if k=1 then OrdinaryFactorCompletion.completeOne z.1 else OrdinaryFactorCompletion.completeTwo w z.1) ∧
          (if k=1 then one n z.1 else two n w z.1).2 ≤ completionBound n := by
        rcases hk with rfl|rfl
        · simpa only [if_true] using one_spec n z.1
        · have large : 4≤n := by have x : 1000000≤n := Nat.le_of_not_gt small; omega
          have cap : Partial 2 z.1 := (selected_spec radius 2 (roundedEdge w)).1
          simpa only [reduceCtorEq,if_false] using two_spec large w z.1 cap
      refine ⟨?_,?_⟩
      · rw [←ans]; exact finish.1
      · have cover := Nat.add_le_add cost finish.2
        exact cover.trans (Nat.add_le_add_right (Nat.le_add_left ..) _)
  · simp [measuredWith,backend,hk]

/-- Unit-tariff specialization. This counts each price lookup as one operation; materialization is separate. -/
def measured (n k : Nat) (w : Weights) := measuredWith n k w (roundedEdge w) 1

theorem measured_spec (n k : Nat) (w : Weights) :
    (measured n k w).1 = backend n k w ∧ (measured n k w).2 ≤ budget n 1 :=
  factor_spec n k w _ (fun _ => rfl) 1

end OrdinaryFallbackStreamed
#print axioms OrdinaryFallbackStreamed.approximate
#print axioms OrdinaryFallbackStreamed.seventy_five_point_one

#print axioms OrdinaryFallbackStreamed.factor_spec
