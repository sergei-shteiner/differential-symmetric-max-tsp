import Differential751Verified
import Mathlib.Data.List.Permutation

/-! A concrete limit on interpreting the program's returned charge as
end-to-end native work. In the C emitted by Lean 4.14 for commit a6de4f8, the initializer of
`OrdinaryLargeEven` eagerly computes `OrdinaryTemplateSetup.prepare 100`.
This file proves facts about the data stored in that computation and the
charge later returned for a valid instance. The compiler observation and
the model that charges for constructing a linked-list spine are external
to these Lean statements. -/
namespace OperationalCounterWitness

open OrdinaryTemplateSetup (prepare)

/-- The library contains a list with precisely j! permutation slots for
each j below the template cutoff. Sharing permutation tails cannot shorten
this outer list of slots. -/
theorem permutation_row (K j : Nat) (hj : j < K) :
    ∃ row ∈ (prepare K).1, row.length = j.factorial := by
  rw [OrdinaryTemplateSetup.prepare_eq]
  refine ⟨(List.range j).permutations, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  · rw [List.length_permutations,List.length_range]

theorem empty_charge : (Differential751Verified.run (n := 0) []).2 = 38 := by rfl

/-- A nondegenerate TSP instance with a valid canonical serialization. -/
def threeCities : RationalInput.Instance 3 := fun _ _ => 0
def input := OrdinaryRationalSerialization.encode threeCities

theorem valid : OrdinaryRationalExactWork.Represents input threeCities :=
  OrdinaryRationalSerialization.valid _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem three_city_charge : (Differential751Verified.run input).2 = 4554 := by
  change 11 + ((OrdinaryRationalExactWork.prepare input).2 + (OrdinaryTourBitWork.small (OrdinaryRationalExactWork.prepare input).1 3).2 + 3) + 2 = 4554
  have prep : (OrdinaryRationalExactWork.prepare input).2 = 2717 := by with_unfolding_all rfl
  have scan : (OrdinaryTourBitWork.small (OrdinaryRationalExactWork.prepare input).1 3).2 = 1821 := by with_unfolding_all rfl
  rw [prep,scan]

/-- Even one row in the persistent library is larger than the entire
counter returned on this symmetric three-city instance. -/
theorem startup_row_exceeds_charge :
    ∃ row ∈ (prepare 100).1, row.length = Nat.factorial 99 ∧
      (Differential751Verified.run input).2 < row.length := by
  obtain ⟨row,mem,sz⟩ := permutation_row 100 99 (by decide)
  refine ⟨row,mem,sz,?_⟩
  rw [sz,three_city_charge]
  exact lt_of_lt_of_le (by decide : 4554 < Nat.factorial 8) (Nat.factorial_le (by decide))

end OperationalCounterWitness

#print axioms OperationalCounterWitness.permutation_row
#print axioms OperationalCounterWitness.empty_charge
#print axioms OperationalCounterWitness.three_city_charge
#print axioms OperationalCounterWitness.startup_row_exceeds_charge
