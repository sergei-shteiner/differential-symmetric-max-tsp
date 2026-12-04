import PrimitiveTree
import OperationalTrace

/-! A closed interpreter for constructor expressions. Cells contain only
addresses. Address zero denotes nil; the next allocation has address
size+1. A projection counts down to the requested address and scans the
heap one list cell at a time. The machine uses no random-access operation. -/
namespace PrimitiveHeap
open PrimitiveTree
abbrev Cell := Nat × Nat
abbrev Heap := List Cell

/-- Mathematical interpretation of a pointer. Heap traversal in this
predicate only specifies the result of reading an allocated cell. -/
inductive Ref (h : Heap) : Nat → Tree → Prop where
  | nil : Ref h 0 .nil
  | pair {p a b : Nat} {x y : Tree} (pos : 0 < p) (inside : p ≤ h.length)
      (atCell : h[h.length - p]? = some (a,b)) (first : Ref h a x) (second : Ref h b y) :
      Ref h p (.pair x y)

theorem Ref.bound {h p x} (r : Ref h p x) : p ≤ h.length := by
  cases r with
  | nil => omega
  | pair _ inside _ _ _ => exact inside

theorem Ref.extend {h p x} (r : Ref h p x) (c : Cell) : Ref (c::h) p x := by
  induction r with
  | nil => exact .nil
  | @pair p a b x y hp hl ha _ _ ia ib =>
    apply Ref.pair hp (by simp; omega) _ ia ib
    have e : (c::h).length - p = (h.length - p)+1 := by simp; omega
    rw [e]
    simpa only [List.getElem?_cons_succ] using ha

inductive Extends : Heap → Heap → Prop where
  | refl (h) : Extends h h
  | push {h j} (hj : Extends h j) (c : Cell) : Extends h (c::j)

theorem Extends.trans {a b c} (ab : Extends a b) (bc : Extends b c) : Extends a c := by
  induction bc with
  | refl => exact ab
  | push _ c ih => exact .push ih c

theorem Extends.keep {h j p x} (hj : Extends h j) (r : Ref h p x) : Ref j p x := by
  induction hj with
  | refl => exact r
  | push _ c ih => exact ih.extend c

inductive Env (h : Heap) : List Nat → List Tree → Prop where
  | nil : Env h [] []
  | cons {p x ps xs} : Ref h p x → Env h ps xs → Env h (p::ps) (x::xs)

theorem Env.keep {h j ps xs} (r : Env h ps xs) (hj : Extends h j) : Env j ps xs := by
  induction r with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hj.keep hd) ih

inductive Frame where
  | pairLeft (b : Expr)
  | pairRight (a : Nat)
  | project (right : Bool)
  | choose (yes no : Expr)

inductive Control where
  | eval (p : Expr)
  | value (a : Nat)
  | index (i : Nat) (xs : List Nat)
  | seek (right : Bool) (remaining address : Nat)
  | scan (right : Bool) (i : Nat) (cells : Heap)
  | done (a : Nat)

structure State where
  control : Control
  stack : List Frame
  heap : Heap
  size : Nat

/-- Each case only reads a fixed number of constructors and creates a
fixed number of new ones. The four variable-length traversals (variable
lookup, subtraction by simultaneous predecessors, list lookup and the
evaluation stack) advance by one constructor per instruction. -/
def step (env : List Nat) : State → State
  | ⟨.eval e,k,h,n⟩ => match e with
    | .var i => ⟨.index i env,k,h,n⟩
    | .nil => ⟨.value 0,k,h,n⟩
    | .pair a b => ⟨.eval a,.pairLeft b :: k,h,n⟩
    | .left a => ⟨.eval a,.project false :: k,h,n⟩
    | .right a => ⟨.eval a,.project true :: k,h,n⟩
    | .ifNil a y z => ⟨.eval a,.choose y z :: k,h,n⟩
  | ⟨.value a,[],h,n⟩ => ⟨.done a,[],h,n⟩
  | ⟨.value a,.pairLeft b :: k,h,n⟩ => ⟨.eval b,.pairRight a :: k,h,n⟩
  | ⟨.value b,.pairRight a :: k,h,n⟩ => ⟨.value (n+1),k,(a,b)::h,n+1⟩
  | ⟨.value a,.choose y z :: k,h,n⟩ => ⟨.eval (match a with | 0 => y | _+1 => z),k,h,n⟩
  | ⟨.value 0,.project _ :: k,h,n⟩ => ⟨.value 0,k,h,n⟩
  | ⟨.value (a+1),.project r :: k,h,n⟩ => ⟨.seek r n (a+1),k,h,n⟩
  | ⟨.index _ [],k,h,n⟩ => ⟨.value 0,k,h,n⟩
  | ⟨.index 0 (x::_),k,h,n⟩ => ⟨.value x,k,h,n⟩
  | ⟨.index (i+1) (_::xs),k,h,n⟩ => ⟨.index i xs,k,h,n⟩
  | ⟨.seek r m 0,k,h,n⟩ => ⟨.scan r m h,k,h,n⟩
  | ⟨.seek r m (a+1),k,h,n⟩ => ⟨.seek r m.pred a,k,h,n⟩
  | ⟨.scan _ _ [],k,h,n⟩ => ⟨.value 0,k,h,n⟩
  | ⟨.scan r 0 ((a,b)::_),k,h,n⟩ => ⟨.value (if r then b else a),k,h,n⟩
  | ⟨.scan r (i+1) (_::xs),k,h,n⟩ => ⟨.scan r i xs,k,h,n⟩
  | ⟨.done a,k,h,n⟩ => ⟨.done a,k,h,n⟩

end PrimitiveHeap
