import PrimitiveCostedTour

/-! Any terminating run of a fixed primitive program on a given input
has exactly one output and exactly one instruction count. These uniqueness
statements also apply to input words outside the tour problem's promise. -/
namespace PrimitivePointerCost
open PrimitiveTree (Tree Expr)

theorem Read.deterministic {xs i x y a b} (r : Read xs i x a) (s : Read xs i y b) :
    x = y ∧ a = b := by
  induction r generalizing y b with
  | empty => cases s; exact ⟨rfl,rfl⟩
  | head => cases s; exact ⟨rfl,rfl⟩
  | tail _ _ ih =>
    cases s with
    | tail _ rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Executes.deterministic {xs e x y a b}
    (r : Executes xs e x a) (s : Executes xs e y b) : x = y ∧ a = b := by
  induction r generalizing y b with
  | var rd =>
    cases s with | var rd' => exact rd.deterministic rd'
  | nil => cases s; exact ⟨rfl,rfl⟩
  | pair _ _ ih₁ ih₂ =>
    cases s with
    | pair left right =>
      obtain ⟨rfl,rfl⟩ := ih₁ left
      obtain ⟨rfl,rfl⟩ := ih₂ right
      exact ⟨rfl,rfl⟩
  | left _ ih =>
    cases s with
    | left child =>
      obtain ⟨rfl,rfl⟩ := ih child
      exact ⟨rfl,rfl⟩
  | right _ ih =>
    cases s with
    | right child =>
      obtain ⟨rfl,rfl⟩ := ih child
      exact ⟨rfl,rfl⟩
  | thenBranch _ _ ih₁ ih₂ =>
    cases s with
    | thenBranch test next =>
      obtain ⟨_,rfl⟩ := ih₁ test
      obtain ⟨rfl,rfl⟩ := ih₂ next
      exact ⟨rfl,rfl⟩
    | elseBranch test _ => cases (ih₁ test).1
  | elseBranch _ _ ih₁ ih₂ =>
    cases s with
    | thenBranch test _ => cases (ih₁ test).1
    | elseBranch test next =>
      obtain ⟨_,rfl⟩ := ih₁ test
      obtain ⟨rfl,rfl⟩ := ih₂ next
      exact ⟨rfl,rfl⟩

end PrimitivePointerCost

namespace PrimitiveCostedTour

theorem Halts.deterministic {code state x y a b}
    (h : Halts code state x a) (j : Halts code state y b) : x = y ∧ a = b := by
  induction h generalizing y b with
  | stop check =>
    cases j with
    | stop check' =>
      obtain ⟨shape,rfl⟩ := check.deterministic check'
      exact ⟨(PrimitiveTree.Tree.pair.inj shape).1,rfl⟩
    | again check' _ _ => cases (check.deterministic check').1
  | again check step _ ih =>
    cases j with
    | stop check' => cases (check.deterministic check').1
    | again check' step' next =>
      obtain ⟨_,rfl⟩ := check.deterministic check'
      obtain ⟨rfl,rfl⟩ := step.deterministic step'
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

theorem Runs.deterministic {code input x y a b}
    (h : Runs code input x a) (j : Runs code input y b) : x = y ∧ a = b := by
  cases h with
  | start boot run =>
    cases j with
    | start boot' run' =>
      obtain ⟨rfl,rfl⟩ := boot.deterministic boot'
      obtain ⟨rfl,rfl⟩ := run.deterministic run'
      exact ⟨rfl,rfl⟩

end PrimitiveCostedTour
#print axioms PrimitiveCostedTour.Runs.deterministic
