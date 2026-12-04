import OrdinaryRequestBitWork
import OperationalTrace

/-! Indexed reads, lengths and append for the row and choice lists in
the conditional-expectation assignment. -/
namespace OperationalAssignmentLists
open OperationalTrace (Within)
open private entry from OrdinaryTourBitWork
open private len length_spec from OrdinaryRequestBitWork
open private appendCount appended from OrdinaryParityBitWork

inductive State (α : Type) where
  | entry (d : α) (xs : List α) (i : Nat)
  | item (x : α)
  | length (xs : List α) (acc : Nat)
  | size (n : Nat)
  | app (xs ys saved : List α)
  | restore (saved ys : List α)
  | list (xs : List α)

def step {α : Type} : State α → State α
  | .entry d [] _ => .item d
  | .entry _ (x::_) 0 => .item x
  | .entry d (_::xs) (i+1) => .entry d xs i
  | .length [] acc => .size acc
  | .length (_::xs) acc => .length xs (acc+1)
  | .app [] ys saved => .restore saved ys
  | .app (x::xs) ys saved => .app xs ys (x::saved)
  | .restore [] ys => .list ys
  | .restore (x::saved) ys => .restore saved (x::ys)
  | s => s

private abbrev one {α : Type} (s : State α) := Within.single (step:=step) s

theorem entry_steps {α : Type} (d : α) (xs : List α) (i : Nat) :
    Within step (.entry d xs i) (.item (entry d xs i).1) (entry d xs i).2 := by
  induction xs generalizing i with
  | nil => exact one _
  | cons x xs ih => cases i with
    | zero => exact (one _).mono (by decide : 1 ≤ 2)
    | succ i =>
      apply ((one (.entry d (x::xs) (i+1))).seq (ih i)).mono
      change 1 + (entry d xs i).2 ≤ (entry d xs i).2+2
      omega

private theorem counting {α : Type} (xs : List α) (acc : Nat) :
    Within step (.length xs acc) (.size (acc+xs.length)) (xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact one _
  | cons x xs ih =>
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (one (.length (x::xs) acc)).seq (ih (acc+1))

theorem length_steps {α : Type} (xs : List α) :
    Within step (.length xs 0) (.size (len xs).1) (len xs).2 := by
  rw [length_spec]
  have h := counting xs 0
  simp only [Nat.zero_add] at h
  exact h.mono (by dsimp only; omega)

private theorem restore_steps {α : Type} (xs ys : List α) :
    Within step (.restore xs ys) (.list (xs.reverse++ys)) (xs.length+1) := by
  induction xs generalizing ys with
  | nil => exact one _
  | cons x xs ih =>
    simpa [List.reverse_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      (one (.restore (x::xs) ys)).seq (ih (x::ys))

private theorem appending {α : Type} (xs ys saved : List α) :
    Within step (.app xs ys saved) (.list (saved.reverse++(xs++ys))) (2*xs.length+saved.length+2) := by
  induction xs generalizing saved with
  | nil =>
    apply ((one (.app [] ys saved)).seq (restore_steps saved ys)).mono
    simp; omega
  | cons x xs ih =>
    have h := (one (.app (x::xs) ys saved)).seq (ih (x::saved))
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at h
    exact h.mono (by simp only [List.length_cons]; omega)

theorem append_steps {α : Type} (xs ys : List α) :
    Within step (.app xs ys []) (.list (appendCount xs ys).1) ((appendCount xs ys).2+1) := by
  rw [appended]
  exact (appending xs ys []).mono (by simp; omega)

end OperationalAssignmentLists
#print axioms OperationalAssignmentLists.append_steps
