import PrimitiveInputLink
import Operational751Verified

/-! Composition for the unrestricted signed rational 751/1000 theorem. The
three hypotheses are compilation equations for the *actual* public source
functions, not quality or asymptotic-time promises from an oracle. -/
namespace PrimitiveInput751
open PrimitiveSource (Codec encode)
open PrimitiveInput
open PrimitiveTree (Expr)
open PrimitiveMachine (Program)
open PrimitiveHeap (Ref)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)
open Operational751Verified (State initial advance)

def observe {n} : State n → List (List Nat)
  | .done route => [route]
  | _ => []

abbrev Linked :=
    ∃ prog : Program, ∃ K d : Nat, ∀ {n} (data : Input n) (w : Instance n),
    Represents data w → (∀ i j,w i j=w j i) →
    let T := (Differential751Verified.run data).1
    T.Perm (List.range n) ∧
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w T ∧
    ∃ h p, Ref h p (encode T) ∧ Within (pipelineStep prog)
      (.wire (.scan ((packet data).wire []) [])) (.solve (.halt p h h.length))
      (K*(payload data+1)^d)

theorem from_code [∀ n, Codec (State n)]
    (beginOK : ∃ p : Expr, ∀ n (x : Input n), p.eval [encode n,encode x]=encode (initial x))
    (stepOK : ∃ p : Expr, ∀ n (s : State n), p.eval [encode n,encode s]=encode (advance s))
    (viewOK : ∃ p : Expr, ∀ n (s : State n), p.eval [encode n,encode s]=encode (observe s)) :
    Linked := by
  obtain ⟨A,e,bound⟩ := Operational751Verified.unclocked
  have stationary {n} (s : State n) (h : observe s≠[]) : advance s=s := by
    cases s <;> first | rfl | exact False.elim (h rfl)
  let out := fun {n} (a : Input n) => (Differential751Verified.run a).1
  obtain ⟨prog,K,d,h⟩ := PrimitiveInput.link (S:=State)
      (@initial) (@advance) (@observe) beginOK stepOK viewOK (@stationary)
      (fun _ _ => True) (@out) ⟨A,e,fun a w _ valid sym =>
        ⟨.done (out a),(bound a w valid sym).2.2,rfl⟩⟩
  refine ⟨prog,K,d,?_⟩
  intro n a w valid sym
  obtain ⟨tour,score,_⟩ := bound a w valid sym
  exact ⟨tour,score,h a w trivial valid sym⟩
end PrimitiveInput751
#print axioms PrimitiveInput751.from_code
