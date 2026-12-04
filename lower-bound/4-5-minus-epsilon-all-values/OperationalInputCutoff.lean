import Differential751Program
import OperationalTrace

/-! The cutoff comparison used before either branch of the public
75.1% algorithm. Each natural is represented by its zero/successor
constructors. A transition inspects one constructor and retains its
predecessor by reference. Inputs in another representation require their
own conversion or comparison implementation. -/
namespace OperationalInputCutoff

open private below from Differential751Program
open OperationalTrace (Within)

inductive State where
  | inspectLimit (size limit : Nat)
  | inspectSize (size limitPred : Nat)
  | done (result : Bool)

/-- Both tests are constructor dispatches. Terminal controls are stationary. -/
def step : State → State
  | .inspectLimit _ 0 => .done false
  | .inspectLimit size (.succ limit) => .inspectSize size limit
  | .inspectSize 0 _ => .done true
  | .inspectSize (.succ size) limit => .inspectLimit size limit
  | .done result => .done result

/-- On every pair of naturals the independent machine reaches the Boolean
reported by the comparison in `Differential751Program.runAt`, within
that very call's reported cost. This includes equality at the cutoff. -/
theorem within_production (size limit : Nat) :
    Within step (.inspectLimit size limit) (.done (below size limit).1) (below size limit).2 := by
  induction size generalizing limit with
  | zero =>
    cases limit with
    | zero => exact OperationalTrace.Within.single _
    | succ k =>
      exact OperationalTrace.Within.enter (OperationalTrace.Within.single _)
  | succ n ih =>
    cases limit with
    | zero => exact OperationalTrace.Within.single _
    | succ k =>
      have h : Within step (.inspectLimit (n+1) (k+1)) (.done (below n k).1)
          ((below n k).2+1+1) :=
        OperationalTrace.Within.enter (OperationalTrace.Within.enter (ih k))
      exact h.mono (by simp [below])

end OperationalInputCutoff

#print axioms OperationalInputCutoff.within_production
