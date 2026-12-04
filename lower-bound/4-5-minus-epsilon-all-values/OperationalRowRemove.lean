import OperationalTrace
import OrdinaryFactorCompletionBits

namespace OperationalRowRemove
open OperationalTrace (Within)
open private cityEq from OrdinaryTourBitWork
open private rowEq remove from OrdinaryFactorCompletionBits
abbrev Row := List Nat
abbrev Rows := List Row
inductive Frame where
  | more (xs ys : Row)
  | matchRow (target r : Row) (rs : Rows)
  | keep (r : Row)
inductive Control where
  | city (x y : Nat)
  | row (x y : Row)
  | remove (target : Row) (rs : Rows)
  | flag (b : Bool)
  | result (rs : Rows)
  | invalid
abbrev State := Control × List Frame

def step : State → State
  | (.city 0 0,k) => (.flag true,k)
  | (.city 0 (_+1),k) | (.city (_+1) 0,k) => (.flag false,k)
  | (.city (x+1) (y+1),k) => (.city x y,k)
  | (.row [] [],k) => (.flag true,k)
  | (.row [] (_::_),k) | (.row (_::_) [],k) => (.flag false,k)
  | (.row (x::xs) (y::ys),k) => (.city x y,.more xs ys :: k)
  | (.flag b,.more xs ys :: k) => if b then (.row xs ys,k) else (.flag false,k)
  | (.remove _ [],k) => (.result [],k)
  | (.remove t (r::rs),k) => (.row t r,.matchRow t r rs :: k)
  | (.flag b,.matchRow t r rs :: k) => if b then (.result rs,k) else (.remove t rs,.keep r :: k)
  | (.result rs,.keep r :: k) => (.result (r::rs),k)
  | (.result rs,[]) => (.result rs,[])
  | _ => (.invalid,[])

private abbrev Run (a b : Control) (k : List Frame) (u : Nat) := Within step (a,k) (b,k) u
private abbrev next (s : State) := Within.single (step:=step) s
private theorem push (s : State) {b : State} {u : Nat} (h : Within step (step s) b u) :
    Within step s b (u+1) := Within.enter h

private theorem eq (x y : Nat) (k : List Frame) : Run (.city x y) (.flag (cityEq x y).1) k (cityEq x y).2 := by
  induction x generalizing y with
  | zero => cases y <;> exact (next _).mono (by change 1≤2; decide)
  | succ x ih =>
    cases y with
    | zero => exact (next _).mono (by change 1≤2; decide)
    | succ y => apply (push (.city (x+1) (y+1),k) (ih y)).mono; simp only [cityEq]; omega

private theorem row (xs ys : Row) (k : List Frame) : Run (.row xs ys) (.flag (rowEq xs ys).1) k (rowEq xs ys).2 := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact (next _).mono (by change 1≤2; decide)
  | cons x xs ih =>
    cases ys with
    | nil => exact (next _).mono (by change 1≤2; decide)
    | cons y ys =>
      have t := push (.row (x::xs) (y::ys),k) (eq x y (.more xs ys :: k))
      cases h : (cityEq x y).1 with
      | false =>
        rw [h] at t
        simp only [rowEq,h,Bool.false_eq_true,if_false]
        apply (t.seq (next _)).mono; omega
      | true =>
        rw [h] at t
        simp only [rowEq,h,if_true]
        apply (t.seq (push (.flag true,.more xs ys :: k) (ih ys))).mono; omega

theorem remove_steps (target : Row) (rs : Rows) (k : List Frame) :
    Run (.remove target rs) (.result (remove target rs).1) k (remove target rs).2 := by
  induction rs generalizing k with
  | nil => exact next _
  | cons r rs ih =>
    have t := push (.remove target (r::rs),k) (row target r (.matchRow target r rs :: k))
    cases h : (rowEq target r).1 with
    | true =>
      rw [h] at t
      simp only [remove,h,if_true]
      apply (t.seq (next _)).mono; omega
    | false =>
      rw [h] at t
      simp only [remove,h,Bool.false_eq_true,if_false]
      have g := push (.flag false,.matchRow target r rs :: k) (ih (.keep r :: k))
      apply ((t.seq g).seq (next _)).mono; omega
end OperationalRowRemove
#print axioms OperationalRowRemove.remove_steps
