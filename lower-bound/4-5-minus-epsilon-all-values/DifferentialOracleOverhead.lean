import DifferentialRatioProgram

/-! Polynomial cost of the reduction outside its single ordinary query.
Only validity of the rational encoding is required. The supplied backend
may return any tour and any counter. -/
namespace DifferentialOracleOverhead

open TourAlgorithm (cutoff capacity layers)
open Differential751Program (Backend runAt budgetAt)
open private below below_spec from Differential751Program
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance)

/-- The ordinary call contributes zero in the exact branch and its own
reported cost on the clipped binary matrix in the large branch. This is
a specification of the charge in an existing run. -/
def queryCharge (k : Nat) (backend : Backend) {n : Nat} (data : Input n) : Nat :=
  if n < cutoff k then 0
  else (backend n (CenterResidualGrids.program data (capacity k)).1.clipped).2

private theorem fixed_tariff (k : Nat) (positive : 0 < k) (backend : Backend)
    {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) :
    (runAt k backend data).2 ≤ budgetAt k (fun _ _ => 0) n (payload data) +
      queryCharge k backend data := by
  obtain ⟨de,dc⟩ := below_spec n (cutoff k)
  by_cases small : n < cutoff k
  · have c := (OrdinaryRationalExactWork.exact_result data w valid k
        (fun vs _ => ⟨vs,.refl _⟩) small).2
    simp only [runAt, de, decide_eq_true small, if_true, queryCharge, if_pos small,
      Nat.add_zero, budgetAt]
    omega
  have large := Nat.le_of_not_gt small
  have many : 0 < layers k := by unfold layers; omega
  have floor : 8*capacity k + 12 ≤ cutoff k := Nat.le_mul_of_pos_left _ many
  have degree : capacity k < n := by omega
  let g := CenterResidualGrids.program data (capacity k)
  let t := (backend n g.1.clipped).1
  let B := CenterResidualGrids.wordBound n (payload data) + 2
  obtain ⟨fit,_,_,_,_,gridCost⟩ :=
    CenterResidualGrids.program_spec data w valid (capacity k) degree
  have guardCost := (OrdinaryRepairBitWork.guarded_spec g.1.signed fit t).2
  change g.2 ≤ CenterResidualGrids.budget n (capacity k) (payload data) at gridCost
  change _ ≤ OrdinaryRepairBitWork.guardBudget n B at guardCost
  simp only [runAt,de,decide_eq_false small,Bool.false_eq_true,if_false,queryCharge,if_neg small]
  change (below n (cutoff k)).2 + g.2 + (backend n g.1.clipped).2 +
    (OrdinaryRepairBitWork.guarded g.1.signed t).2 + 4 ≤
    (3*n+2) + _ + _ + 0 + OrdinaryRepairBitWork.guardBudget n B + 4 + (backend n g.1.clipped).2
  omega

/-- For each fixed positive precision, one polynomial bounds all work
other than the ordinary call for every backend, even on asymmetric
instances. Its constants do not depend on the tour or the query cost. -/
theorem polynomial_overhead (k : Nat) (positive : 0 < k) :
    ∃ A j : Nat, ∀ (backend : Backend) {n : Nat} (data : Input n)
      (w : Instance n), Represents data w →
      (runAt k backend data).2 ≤ A * (payload data + 1)^j + queryCharge k backend data := by
  obtain ⟨A,j,tariff⟩ := Differential751Polynomial.fixed_budget k
    (Differential751Polynomial.constant 0)
  refine ⟨A*2^j,j,?_⟩
  intro backend n data w valid
  have size := Differential751Polynomial.city_count data w valid
  have l : n + payload data + 1 ≤ 2*(payload data + 1) := by omega
  have bound := (tariff n (payload data)).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left l j))
  refine (fixed_tariff k positive backend data w valid).trans (Nat.add_le_add_right ?_ _)
  simpa only [mul_pow,←Nat.mul_assoc] using bound

end DifferentialOracleOverhead

#print axioms DifferentialOracleOverhead.polynomial_overhead
