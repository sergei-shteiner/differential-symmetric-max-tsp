import OperationalPublic751
import OperationalOrdinaryProgram
import OperationalClockRun

/-! No stage or running-time hypotheses. The clocked interpreter returns
the same itinerary as the source, together with the exact first halting
time of its own execution on the declared pointer machine. -/
namespace Operational751Verified
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)

abbrev parts := OperationalPublic751.parts OperationalOrdinaryProgram.even
abbrev State (n : Nat) := Operational751Dispatch.State parts n
abbrev advance {n} : State n → State n := Operational751Dispatch.step parts
abbrev initial {n} (data : Input n) : State n := Operational751Dispatch.initial parts data

def finish {n} : State n → Option (List Nat)
  | .done xs => some xs
  | _ => none

abbrev step {n} := OperationalClock.tick (@advance n) (@finish n)
abbrev start {n} (data : Input n) : OperationalClock.State (State n) (List Nat) :=
  .running (initial data) 0

private theorem fixed {n} (s : State n) (xs : List Nat) (h : finish s=some xs) : advance s=s := by
  cases s <;> simp [finish] at h <;> rfl

theorem unclocked :
    ∃ K e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j = w j i) →
      let out := (Differential751Verified.run data).1
      out.Perm (List.range n) ∧ score w (shortest w).val +
        (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w out ∧
      Within advance (initial data) (.done out) (K*(payload data+1)^e) :=
  OperationalPublic751.from_even OperationalOrdinaryProgram.even OperationalUniformEven.budget
    OperationalOrdinaryProgram.even_time OperationalUniformEven.polynomial

theorem verified :
    ∃ K e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
      Represents data w → (∀ i j, w i j=w j i) →
      let out := (Differential751Verified.run data).1
      out.Perm (List.range n) ∧ score w (shortest w).val +
        (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w out ∧
      ∃ t, t≤K*(payload data+1)^e ∧ step^[t] (start data)=.halted out t ∧
        ∀ j<t, OperationalClock.stopped (step^[j] (start data))=false := by
  obtain ⟨A,e,b⟩ := unclocked
  refine ⟨A+1,e,?_⟩
  intro n data w valid sym
  obtain ⟨perm,ratio,tr⟩ := b data w valid sym
  obtain ⟨t,lim,halt,first⟩ := OperationalClock.measured advance finish fixed _ _ _ _ tr rfl
  refine ⟨perm,ratio,t,?_,halt,first⟩
  have pos := Nat.one_le_pow e (payload data+1) (by omega)
  rw [Nat.add_mul,Nat.one_mul]; omega

private theorem terminates {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w)
    (sym : ∀ i j,w i j=w j i) : OperationalClock.Terminates advance finish (start data) := by
  obtain ⟨_,_,p⟩ := verified
  obtain ⟨t,_,h,_⟩ := (p data w valid sym).2.2
  exact ⟨t,by rw [h]; rfl⟩

/-- Only the serialized input is read at run time. The rational instance and
its representation and symmetry proofs are used to establish termination. -/
def run {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i) :
    List Nat × Nat :=
  OperationalClock.execute advance finish (start data) (terminates data w valid sym)

/-- The returned count is simultaneously the exact first halting time and
bounded by one uniform polynomial in the signed rational input length. -/
theorem end_to_end :
    ∃ K e : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n) (valid : Represents data w) (sym : ∀ i j,w i j=w j i),
      let a := run data w valid sym
      a.1=(Differential751Verified.run data).1 ∧ a.1.Perm (List.range n) ∧
      score w (shortest w).val+(751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w a.1 ∧
      a.2≤K*(payload data+1)^e ∧ step^[a.2] (start data)=.halted a.1 a.2 ∧
      ∀ j<a.2, OperationalClock.stopped (step^[j] (start data))=false := by
  obtain ⟨K,e,all⟩ := verified
  refine ⟨K,e,?_⟩
  intro n data w valid sym
  obtain ⟨perm,ratio,t,lim,halt,first⟩ := all data w valid sym
  have eq := OperationalClock.execute_result advance finish (start data) _ t t (terminates data w valid sym) halt
  change run data w valid sym=((Differential751Verified.run data).1,t) at eq
  dsimp only
  rw [eq]
  exact ⟨rfl,perm,ratio,lim,halt,first⟩
end Operational751Verified
#print axioms Operational751Verified.end_to_end
