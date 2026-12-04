import PrimitiveTree

/-! Primitive evaluation on immutable constructor cells. A value denotes
a reference. The instruction set can allocate a pair, read either field,
branch on nil, obtain nil, or fetch a variable from an environment. There
is no primitive that applies an arbitrary Lean function. -/
namespace PrimitivePointerCost
open PrimitiveTree (Tree Expr)

inductive Read : List Tree → Nat → Tree → Nat → Prop where
  | empty (i) : Read [] i .nil 1
  | head (x xs) : Read (x::xs) 0 x 1
  | tail {i xs v t} (x) : Read xs i v t → Read (x::xs) (i+1) v (t+1)

inductive Executes (xs : List Tree) : Expr → Tree → Nat → Prop where
  | var {i v t} : Read xs i v t → Executes xs (.var i) v t
  | nil : Executes xs .nil .nil 1
  | pair {a b x y k l} : Executes xs a x k → Executes xs b y l →
      Executes xs (.pair a b) (.pair x y) (k+l+1)
  | left {a v k} : Executes xs a v k → Executes xs (.left a) v.left (k+1)
  | right {a v k} : Executes xs a v k → Executes xs (.right a) v.right (k+1)
  | thenBranch {a y z v k l} : Executes xs a .nil k → Executes xs y v l →
      Executes xs (.ifNil a y z) v (k+l+1)
  | elseBranch {a y z x h v k l} : Executes xs a (.pair x h) k → Executes xs z v l →
      Executes xs (.ifNil a y z) v (k+l+1)

def bound : Expr → Nat
  | .nil => 1
  | .var i => i+1
  | .pair a b => bound a+bound b+1
  | .left a | .right a => bound a+1
  | .ifNil a y z => bound a+max (bound y) (bound z)+1

private theorem read (xs : List Tree) (i : Nat) :
    ∃ t ≤ i+1, Read xs i (xs.getD i .nil) t := by
  induction xs generalizing i with
  | nil => exact ⟨1,by omega,by simpa [List.getD] using Read.empty i⟩
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨1,by omega,by simpa [List.getD] using Read.head x xs⟩
    | succ i =>
      obtain ⟨t,h,r⟩ := ih i
      exact ⟨t+1,by omega,by simpa [List.getD] using Read.tail x r⟩

/-- A fixed expression admits a uniform bound independent of the depth
of the heap reached through an input reference. -/
theorem executes (e : Expr) (xs : List Tree) :
    ∃ k ≤ bound e, Executes xs e (e.eval xs) k := by
  induction e with
  | var i =>
    obtain ⟨t,h,r⟩ := read xs i
    exact ⟨t,h,.var r⟩
  | nil => exact ⟨1,Nat.le_refl _,.nil⟩
  | pair a b ha hb =>
    obtain ⟨k,lk,r⟩ := ha; obtain ⟨j,lj,s⟩ := hb
    exact ⟨_,by simp only [bound]; omega,.pair r s⟩
  | left a hp =>
    obtain ⟨k,h,r⟩ := hp
    exact ⟨_,by simp only [bound]; omega,.left r⟩
  | right a hp =>
    obtain ⟨k,h,r⟩ := hp
    exact ⟨_,by simp only [bound]; omega,.right r⟩
  | ifNil a y z ha hy hz =>
    obtain ⟨k,h,r⟩ := ha
    cases eq : a.eval xs with
    | nil =>
      obtain ⟨j,lj,s⟩ := hy
      exact ⟨k+j+1,by simp only [bound]; omega,by simpa only [Expr.eval,eq] using Executes.thenBranch (eq ▸ r) s⟩
    | pair u v =>
      obtain ⟨j,lj,s⟩ := hz
      exact ⟨k+j+1,by simp only [bound]; omega,by simpa only [Expr.eval,eq] using Executes.elseBranch (eq ▸ r) s⟩
end PrimitivePointerCost
#print axioms PrimitivePointerCost.executes
