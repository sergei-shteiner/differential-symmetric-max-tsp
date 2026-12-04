import Mathlib.Logic.Function.Iterate

/-! A closed first-order language over binary constructor trees. Branches
test for nil and variables are fixed positions in the input environment. -/
namespace PrimitiveTree

inductive Tree where
  | nil
  | pair (left right : Tree)
  deriving Inhabited, Repr

namespace Tree
def left : Tree → Tree
  | .nil => .nil
  | .pair a _ => a

def right : Tree → Tree
  | .nil => .nil
  | .pair _ b => b
end Tree

inductive Expr where
  | var (index : Nat)
  | nil
  | pair (a b : Expr)
  | left (a : Expr)
  | right (a : Expr)
  | ifNil (test yes no : Expr)
  deriving Inhabited, Repr

def Expr.eval : Expr → List Tree → Tree
  | .var i, xs => xs.getD i .nil
  | .nil, _ => .nil
  | .pair a b, xs => .pair (a.eval xs) (b.eval xs)
  | .left a, xs => (a.eval xs).left
  | .right a, xs => (a.eval xs).right
  | .ifNil a y n, xs => match a.eval xs with
    | .nil => y.eval xs
    | .pair _ _ => n.eval xs

end PrimitiveTree
