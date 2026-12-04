import Operational751Verified
import OperationalChargeSize

/-! Relate the exact time returned by the new interpreter to the original
source charge. Dimensions zero and one are handled directly, since a
single input denominator can have arbitrary length without being read. -/
namespace Operational751Verified
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance)
open TourAlgorithm (cutoff)
open Differential751Program (parameter)
open private below below_spec from Differential751Program
open private fixed terminates from Operational751Verified

private theorem small_source {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (sym : ∀ i j,w i j=w j i) (small : n<cutoff parameter) :
    (run data w valid sym).2≤11*(Differential751Verified.run data).2+1 := by
  have yes := (below_spec n (cutoff parameter)).1.trans (decide_eq_true small)
  have impossible : (below n (cutoff parameter)).1=false → False := by simp [yes]
  have calls : Operational751Dispatch.Calls parts data 11 :=
    ⟨fun _ => OperationalExact751.call data,fun h => False.elim (impossible h),
     fun h => False.elim (impossible h),fun h => False.elim (impossible h)⟩
  have tr := Operational751Dispatch.within_public parts data 11 (by decide) calls
  obtain ⟨t,lim,halt,_⟩ := OperationalClock.measured advance finish fixed _ _ _ _ tr rfl
  have eq := OperationalClock.execute_result advance finish (start data) _ t t (terminates data w valid sym) halt
  change run data w valid sym=((Differential751Verified.run data).1,t) at eq
  rw [eq]; exact lim

/-- A fixed polynomial of the old reported charge bounds the first
halting time for every valid signed, symmetric rational instance. -/
theorem source_charge_bound :
    ∃ A e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i),
      let C := (Differential751Verified.run data).2
      (run data w valid sym).2 ≤ A*(4*C+1)^e + 11*C+1 := by
  obtain ⟨A,e,b⟩ := end_to_end
  refine ⟨A,e,?_⟩
  intro n data w valid sym
  by_cases two : 2≤n
  · have size := OperationalChargeSize.public_size data w valid two
    have old := (b data w valid sym).2.2.2.1
    have power := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) e)
    exact (old.trans power).trans (by omega)
  · have cut : 2≤cutoff parameter := by norm_num [cutoff,parameter,TourAlgorithm.capacity,TourAlgorithm.layers]
    exact (small_source data w valid sym (by omega)).trans (by omega)
end Operational751Verified
#print axioms Operational751Verified.source_charge_bound
