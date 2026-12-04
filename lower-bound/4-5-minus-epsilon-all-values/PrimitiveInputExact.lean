import PrimitiveInputLink
import PrimitiveInputExactStart
import PrimitiveInputExactStep

/-! A physical, halting implementation of the complete public exact branch.
Inputs arrive as finite-alphabet tape symbols. Time counts the tape scanner,
all allocations and sequential heap reads in the parser and the solver. -/
namespace PrimitiveInputExact
open PrimitiveSource (Codec encode)
open PrimitiveInput
open PrimitiveTree (Expr)
open PrimitiveMachine (Program)
open PrimitiveHeap (Ref)
open OperationalTrace (Within)
open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)
open Differential751Program (parameter)
open TourAlgorithm (cutoff)
open private below below_spec from Differential751Program

private def view {n} : OperationalExact751.State n → List (List Nat)
  | .done route => [route]
  | _ => []

private theorem compiledView : ∃ p : Expr, ∀ n (s : OperationalExact751.State n),
    p.eval [encode n,encode s]=encode (view s) := by derive_primitive

private theorem fixed {n} (s : OperationalExact751.State n) (h : view s ≠ []) :
    OperationalExact751.step s=s := by
  cases s <;> first | rfl | exact False.elim (h rfl)

private theorem semantic : ∃ A e : Nat, ∀ {n} (data : Input n) (w : Instance n),
    n<cutoff parameter → Represents data w → (∀ i j,w i j=w j i) →
    ∃ z, Within OperationalExact751.step (OperationalExact751.start data) z
      (A*(payload data+1)^e) ∧ view z=[(Differential751Verified.run data).1] := by
  obtain ⟨A,e,b⟩ := Differential751Verified.verified
  refine ⟨10*A,e,?_⟩
  intro n data w small valid sym
  have yes := (below_spec n (cutoff parameter)).1.trans (decide_eq_true small)
  have old := (b data w valid sym).2.2
  simp only [Differential751Verified.run,Differential751Program.program,
    Differential751Program.runAt,yes,if_true] at old ⊢
  refine ⟨.done (OrdinaryRationalExactWork.exact data).1,
    (OperationalExact751.exact_steps data).mono ?_,rfl⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  omega

/-- One finite program works at every dimension below the fixed cutoff,
uniformly in arbitrarily large rational numerators and denominators. -/
theorem end_to_end :
    ∃ prog : Program, ∃ K d : Nat, ∀ {n} (data : Input n) (w : Instance n),
    n<cutoff parameter → Represents data w → (∀ i j,w i j=w j i) →
    let T := (Differential751Verified.run data).1
    T.Perm (List.range n) ∧
    score w (shortest w).val + (751/1000 : ℚ)*(score w (longest w).val-score w (shortest w).val) ≤ score w T ∧
    ∃ h p, Ref h p (encode T) ∧ Within (pipelineStep prog)
      (.wire (.scan ((packet data).wire []) [])) (.solve (.halt p h h.length))
      (K*(payload data+1)^d) := by
  obtain ⟨prog,K,d,h⟩ := PrimitiveInput.link (S:=OperationalExact751.State)
    (@OperationalExact751.start) (@OperationalExact751.step) (@view)
    PrimitiveSource.exact_start PrimitiveSource.exact_step compiledView (@fixed)
    (fun n _ => n<cutoff parameter) (fun x => (Differential751Verified.run x).1) semantic
  refine ⟨prog,K,d,?_⟩
  intro n data w small valid sym
  obtain ⟨_,_,quality⟩ := Differential751Verified.verified
  have answer := quality data w valid sym
  exact ⟨answer.1,answer.2.1,h data w small valid sym⟩
end PrimitiveInputExact
#print axioms PrimitiveInputExact.end_to_end
