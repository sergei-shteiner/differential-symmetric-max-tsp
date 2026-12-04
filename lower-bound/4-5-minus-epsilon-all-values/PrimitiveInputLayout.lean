import PrimitiveTree
import Differential751Polynomial

/-! Constructor-tree layout of the public matrix. The wire format below
uses binary city numbers; their in-memory layout uses unary successors. -/
namespace PrimitiveInput
open PrimitiveTree (Tree)
open OrdinaryRationalExactWork (Input)
open RationalBitPreparation (Fraction Word)

def unary : Nat → Tree
  | 0 => .nil
  | n+1 => .pair .nil (unary n)

def flag : Bool → Tree
  | false => .nil
  | true => .pair .nil .nil

def chain {α} (enc : α → Tree) : List α → Tree
  | [] => .nil
  | x::xs => .pair (enc x) (chain enc xs)

def fraction (f : Fraction) : Tree :=
  .pair .nil (.pair (flag f.negative) (.pair (chain flag f.num) (.pair (chain flag f.den) .nil)))

def cell {n} (x : OrdinaryRationalExactWork.Key n × Fraction) : Tree :=
  .pair (.pair (unary x.1.1.val) (unary x.1.2.val)) (fraction x.2)

def argument {n} (data : Input n) : Tree :=
  .pair (unary n) (chain cell data)
end PrimitiveInput
