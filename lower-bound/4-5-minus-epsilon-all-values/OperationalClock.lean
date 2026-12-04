import OperationalTrace

/-! Count transitions by incrementing one unary register. The final halt
instruction counts as a transition. A run returns its exact first halting
time, including that instruction. -/
namespace OperationalClock
open OperationalTrace (Within)

inductive State (S O : Type) where
  | running (s : S) (ticks : Nat)
  | halted (out : O) (ticks : Nat)

def tick (advance : S → S) (finish : S → Option O) : State S O → State S O
  | .running s t => match finish s with
    | none => .running (advance s) (t+1)
    | some out => .halted out (t+1)
  | .halted out t => .halted out t

def stopped : State S O → Bool
  | .running _ _ => false
  | .halted _ _ => true

private theorem first (advance : S → S) (finish : S → Option O)
    (steady : ∀ s out, finish s=some out → advance s=s) (s : S) (out : O) (k base : Nat)
    (observed : finish (advance^[k] s)=some out) :
    ∃ j ≤ k, (tick advance finish)^[j+1] (.running s base) = .halted out (base+(j+1)) ∧
      ∀ i ≤ j, stopped ((tick advance finish)^[i] (.running s base))=false := by
  induction k generalizing s base with
  | zero =>
    change finish s=some out at observed
    refine ⟨0,Nat.le_refl 0,?_,?_⟩
    · simp [tick,observed]
    · intro i hi
      obtain rfl : i=0 := by omega
      rfl
  | succ k ih =>
    cases h : finish s with
    | some v =>
      have fixed := steady s v h
      have all : ∀ t, advance^[t] s=s := by
        intro t; induction t with
        | zero => rfl
        | succ t ht => rw [Function.iterate_succ_apply,fixed,ht]
      rw [all] at observed
      have eq := Option.some.inj (h.symm.trans observed)
      subst v
      refine ⟨0,Nat.zero_le _,?_,?_⟩
      · simp [tick,h]
      · intro i hi
        obtain rfl : i=0 := by omega
        rfl
    | none =>
      rw [Function.iterate_succ_apply] at observed
      obtain ⟨j,hj,done,early⟩ := ih (advance s) (base+1) observed
      refine ⟨j+1,by omega,?_,?_⟩
      · rw [Function.iterate_succ_apply]
        simpa [tick,h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using done
      · intro i hi
        cases i with
        | zero => rfl
        | succ i =>
          rw [Function.iterate_succ_apply]
          simpa [tick,h] using early i (by omega)

theorem measured (advance : S → S) (finish : S → Option O)
    (steady : ∀ s out, finish s=some out → advance s=s) (s y : S) (out : O) (C : Nat)
    (trace : Within advance s y C) (endState : finish y=some out) :
    ∃ t, t≤C+1 ∧ (tick advance finish)^[t] (.running s 0) = .halted out t ∧
      ∀ i<t, stopped ((tick advance finish)^[i] (.running s 0))=false := by
  obtain ⟨k,hk,h⟩ := trace
  obtain ⟨j,hj,done,early⟩ := first advance finish steady s out k 0 (h ▸ endState)
  exact ⟨j+1,by omega,by simpa using done,fun i hi => early i (by omega)⟩
end OperationalClock
#print axioms OperationalClock.measured
