import OperationalClock
import Mathlib.Data.Nat.Find

/-! A total interpreter on terminating states. The witness used by the
termination checker is a proposition and is erased from compiled code.
Execution stops as soon as the halt constructor is observed. -/
namespace OperationalClock
open State
variable (advance : S → S) (finish : S → Option O)
abbrev Terminates (z : State S O) := ∃ k : Nat, stopped ((tick advance finish)^[k] z)=true

private theorem next_terminates {s : S} {c : Nat} (h : Terminates advance finish (.running s c)) :
    Terminates advance finish (tick advance finish (.running s c)) := by
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => contradiction
  | succ k => exact ⟨k,by simpa only [Function.iterate_succ_apply] using hj⟩

private theorem remaining_lt {s : S} {c : Nat} (h : Terminates advance finish (.running s c)) :
    Nat.find (next_terminates advance finish h) < Nat.find h := by
  have reached := Nat.find_spec h
  cases ht : Nat.find h with
  | zero => rw [ht] at reached; contradiction
  | succ k =>
    rw [ht,Function.iterate_succ_apply] at reached
    exact Nat.lt_succ_of_le (Nat.find_min' _ reached)

def execute (z : State S O) (h : Terminates advance finish z) : O × Nat :=
  match z with
  | .halted o c => (o,c)
  | .running s c => execute (tick advance finish (.running s c)) (next_terminates advance finish h)
termination_by Nat.find h
decreasing_by exact remaining_lt advance finish _

theorem execute_result (z : State S O) (out : O) (c k : Nat) (h : Terminates advance finish z)
    (trace : (tick advance finish)^[k] z = .halted out c) : execute advance finish z h=(out,c) := by
  induction k generalizing z with
  | zero =>
    change z = .halted out c at trace
    subst z; rw [execute]
  | succ k ih =>
    cases z with
    | running s base =>
      rw [execute]
      exact ih _ _ (by simpa only [Function.iterate_succ_apply] using trace)
    | halted o t =>
      have stable : ∀ j, (tick advance finish)^[j] (.halted o t)=.halted o t := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply]; exact ih
      rw [stable] at trace
      cases trace
      rw [execute]
end OperationalClock
#print axioms OperationalClock.execute_result
