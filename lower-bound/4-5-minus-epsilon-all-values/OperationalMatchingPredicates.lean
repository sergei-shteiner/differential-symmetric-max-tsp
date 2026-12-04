import OperationalTrace
import OrdinaryFactorEdgeListBits

/-! Unary endpoint comparisons for the matching completion and the final
lexicographic sort. Boolean expressions have only equality, order and two
binary connectives. The transition evaluates one constructor at a time. -/
namespace OperationalMatchingPredicates
open OperationalTrace (Within)
open OrdinaryInitialOptimization (EdgeId label)
open OrdinaryFactorEdgeListBits (leNat)
open private cityEq from OrdinaryTourBitWork

inductive Op where | both | either
def Op.apply : Op → Bool → Bool → Bool
  | .both, a, b => a && b
  | .either, a, b => a || b

inductive Expr where
  | eq (a b : Nat)
  | le (a b : Nat)
  | combine (op : Op) (left right : Expr)

def eval : Expr → Bool × Nat
  | .eq a b => cityEq a b
  | .le a b => leNat a b
  | .combine op l r =>
    let a := eval l
    let b := eval r
    (op.apply a.1 b.1,a.2+b.2+3)

inductive Frame where
  | right (op : Op) (e : Expr)
  | join (op : Op) (left : Bool)

inductive Control where | expr (e : Expr) | flag (b : Bool)
abbrev State := Control × List Frame

def step : State → State
  | (.expr (.eq 0 0),k) => (.flag true,k)
  | (.expr (.eq 0 (_+1)),k) | (.expr (.eq (_+1) 0),k) => (.flag false,k)
  | (.expr (.eq (a+1) (b+1)),k) => (.expr (.eq a b),k)
  | (.expr (.le 0 _),k) => (.flag true,k)
  | (.expr (.le (_+1) 0),k) => (.flag false,k)
  | (.expr (.le (a+1) (b+1)),k) => (.expr (.le a b),k)
  | (.expr (.combine op l r),k) => (.expr l,.right op r::k)
  | (.flag a,.right op r::k) => (.expr r,.join op a::k)
  | (.flag b,.join op a::k) => (.flag (op.apply a b),k)
  | (.flag b,[]) => (.flag b,[])

private abbrev Run (e : Expr) (k : List Frame) :=
  Within step (.expr e,k) (.flag (eval e).1,k) (eval e).2
private abbrev one (s : State) := Within.single (step:=step) s

private theorem eq_run (a b : Nat) (k : List Frame) : Run (.eq a b) k := by
  induction a generalizing b with
  | zero => cases b <;> exact (one _).mono (by decide : 1≤2)
  | succ a ih =>
    cases b with
    | zero => exact (one _).mono (by decide : 1≤2)
    | succ b =>
      apply ((one (.expr (.eq (a+1) (b+1)),k)).seq (ih b)).mono
      change 1 + (cityEq a b).2 ≤ (cityEq a b).2+2
      omega

private theorem le_run (a b : Nat) (k : List Frame) : Run (.le a b) k := by
  induction a generalizing b with
  | zero => exact (one _).mono (by decide : 1≤2)
  | succ a ih =>
    cases b with
    | zero => exact (one _).mono (by decide : 1≤2)
    | succ b =>
      apply ((one (.expr (.le (a+1) (b+1)),k)).seq (ih b)).mono
      change 1 + (leNat a b).2 ≤ (leNat a b).2+3
      omega

theorem run (p : Expr) (k : List Frame) : Run p k := by
  induction p generalizing k with
  | eq a b => exact eq_run a b k
  | le a b => exact le_run a b k
  | combine op l r il ir =>
    have u := (one (.expr (.combine op l r),k)).seq (il (.right op r::k))
    have v := (one (.flag (eval l).1,.right op r::k)).seq (ir (.join op (eval l).1::k))
    apply ((u.seq v).seq (one (.flag (eval r).1,.join op (eval l).1::k))).mono
    change 1+(eval l).2+(1+(eval r).2)+1 ≤ (eval l).2+(eval r).2+3
    omega

def incident {n : Nat} (v : Nat) (e : EdgeId n) :=
  Expr.combine .either (.eq v (label e).1) (.eq v (label e).2)

def paired {n : Nat} (e : EdgeId n) (a b : Nat) :=
  Expr.combine .either (.combine .both (.eq (label e).1 a) (.eq (label e).2 b))
    (.combine .both (.eq (label e).1 b) (.eq (label e).2 a))

def before {n : Nat} (e g : EdgeId n) :=
  Expr.combine .either (.le ((label e).1+1) (label g).1)
    (.combine .both (.eq (label e).1 (label g).1) (.le (label e).2 (label g).2))

end OperationalMatchingPredicates
#print axioms OperationalMatchingPredicates.run
