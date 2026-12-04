import OperationalAssignmentRequest
import OrdinaryAssignmentBitWork

/-! Obtain the endpoint multiplier for one candidate assignment, including
the default value of an unread choice and a separate comparison with the
current round. -/
namespace OperationalAssignmentMultiplier
open OperationalTrace (Within)
open OrdinaryMaskBitWork (owner)
open OrdinaryRequestBitWork (requestBits)
open private cityEq entry from OrdinaryTourBitWork
open private leq mult from OrdinaryAssignmentBitWork
abbrev Rows := List (List Nat)
abbrev Choices := List (Fin 5)

inductive State where
  | start
  | owner (s : OperationalMatrixReads.State)
  | request (a : Nat) (s : OperationalAssignmentRequest.State)
  | entry (a : Nat) (want : Fin 5) (s : OperationalAssignmentLists.State (Fin 5))
  | current (a : Nat) (want prior : Fin 5) (s : OperationalMatchingPredicates.State)
  | equal (a : Nat) (s : OperationalMatchingPredicates.State)
  | le (a b : Nat) (hit : Bool)
  | done (u : Nat)

def step (rs : Rows) (xs : Choices) (j : Nat) (i : Fin 5) (v : Nat) : State → State
  | .start => .owner (.owner v rs,[])
  | .owner (.idx a,[]) => .request a (.request rs v,[])
  | .owner s => .owner (OperationalMatrixReads.step s)
  | .request a (.choice want,[]) => .entry a want (.entry 0 xs a)
  | .request a s => .request a (OperationalAssignmentRequest.step s)
  | .entry a want (.item prior) => .current a want prior (.expr (.eq a j),[])
  | .entry a want s => .entry a want (OperationalAssignmentLists.step s)
  | .current a want prior (.flag b,[]) =>
    .equal a (.expr (.eq (if b then i else prior).val want.val),[])
  | .current a want prior s => .current a want prior (OperationalMatchingPredicates.step s)
  | .equal a (.flag hit,[]) => .le a j hit
  | .equal a s => .equal a (OperationalMatchingPredicates.step s)
  | .le 0 _ hit => .done (if hit then 5 else 0)
  | .le (_+1) 0 _ => .done 1
  | .le (a+1) (b+1) hit => .le a b hit
  | .done u => .done u

section
variable (rs : Rows) (xs : Choices) (j : Nat) (i : Fin 5) (v : Nat)
local notation "next" => step rs xs j i v

private theorem le_steps (a b : Nat) (hit : Bool) :
    Within next (.le a b hit) (.done (if (leq a b).1 then (if hit then 5 else 0) else 1))
      (leq a b).2 := by
  induction a generalizing b with
  | zero => exact (Within.single _).mono (by decide : 1≤2)
  | succ a ih =>
    cases b with
    | zero => exact (Within.single _).mono (by decide : 1≤2)
    | succ b =>
      apply ((Within.single (step:=next) (.le (a+1) (b+1) hit)).seq (ih b)).mono
      change 1 + (leq a b).2 ≤ (leq a b).2 + 2; omega

theorem run : Within next .start (.done (mult rs xs j i v).1) (6*(mult rs xs j i v).2) := by
  let a := (owner v rs).1
  let want := (requestBits rs v).1
  let prior := (entry (0 : Fin 5) xs a).1
  let selected := if (cityEq a j).1 then i else prior
  let hit := (cityEq selected.val want.val).1
  have b := Within.lift (outer:=next) State.owner
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatrixReads.owner_steps v rs [])
  have w := Within.lift (outer:=next) (State.request a)
    (by intro ⟨c,l⟩; cases c <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentRequest.run rs v [])
  have p := Within.lift (outer:=next) (State.entry a want)
    (by intro s; cases s <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalAssignmentLists.entry_steps 0 xs a)
  have c := Within.lift (outer:=next) (State.current a want prior)
    (by intro ⟨u,l⟩; cases u <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (.eq a j) [])
  have e := Within.lift (outer:=next) (State.equal a)
    (by intro ⟨u,l⟩; cases u <;> cases l <;> first | exact Or.inl rfl | exact Or.inr rfl)
    (OperationalMatchingPredicates.run (.eq selected.val want.val) [])
  have one := Within.single (step:=next)
  have front := (((((one .start).seq b).seq (one _)).seq w).seq (one _)).seq p
  have end' := (((((one (.entry a want (.item prior))).seq c).seq (one _)).seq e).seq
    (one _)).seq (le_steps rs xs j i v a j hit)
  apply (front.seq end').mono
  simp only [mult,OperationalMatchingPredicates.eval,a,want,prior,selected,hit]
  omega

end
end OperationalAssignmentMultiplier
#print axioms OperationalAssignmentMultiplier.run
