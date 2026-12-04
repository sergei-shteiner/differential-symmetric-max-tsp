import PrimitiveSourceCodec

/-! A finite instruction expression can inspect only a bounded depth of its
input. In particular it cannot conceal a comparison of two unbounded unary
integers behind one transition. This is a property of the instruction language
itself, independent of the source compiler or of an IR regression check. -/
namespace PrimitiveTree.Locality

def truncate : Nat → Tree → Tree
  | 0, _ => .nil
  | _+1, .nil => .nil
  | k+1, .pair a b => .pair (truncate k a) (truncate k b)

private theorem cut_twice (x : Tree) (j k : Nat) (h : j≤k) :
    truncate j (truncate k x) = truncate j x := by
  induction j generalizing x k with
  | zero => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => cases x with
      | nil => rfl
      | pair l r => simp only [truncate,ih _ _ (by omega : j≤k)]

private def agree (k : Nat) (xs ys : List Tree) :=
  ∀ i : Nat, truncate k (xs.getD i .nil)=truncate k (ys.getD i .nil)

private theorem weaker {j k : Nat} {xs ys} (h : j≤k) (a : agree k xs ys) : agree j xs ys := by
  intro i
  simpa only [cut_twice _ _ _ h] using congrArg (truncate j) (a i)

/-- The extra input depth sufficient to determine a given depth of the output. -/
def depth : Expr → Nat
  | .var _ | .nil => 0
  | .pair a b => max (depth a) (depth b)
  | .left a | .right a => depth a+1
  | .ifNil c a b => max (depth c+1) (max (depth a) (depth b))

private theorem cut_left (x : Tree) (k : Nat) : truncate k x.left = (truncate (k+1) x).left := by
  cases x <;> cases k <;> rfl
private theorem cut_right (x : Tree) (k : Nat) : truncate k x.right = (truncate (k+1) x).right := by
  cases x <;> cases k <;> rfl

/-- Agreement of the inputs to depth k+depth p determines the output to depth k. -/
theorem dependence (p : Expr) (k : Nat) (xs ys : List Tree)
    (h : ∀ i : Nat, truncate (k+depth p) (xs.getD i .nil)=truncate (k+depth p) (ys.getD i .nil)) :
    truncate k (p.eval xs)=truncate k (p.eval ys) := by
  induction p generalizing k with
  | var i => exact h i
  | nil => rfl
  | pair a b ha hb =>
    cases k with
    | zero => rfl
    | succ k =>
      have x := ha k (weaker (k:=k+1+max (depth a) (depth b)) (by omega) h)
      have y := hb k (weaker (k:=k+1+max (depth a) (depth b)) (by omega) h)
      simp only [Expr.eval, truncate, x,y]
  | left a ih =>
    rw [Expr.eval,Expr.eval,cut_left,cut_left]
    exact congrArg Tree.left (ih (k+1) (weaker (k:=k+(depth a+1)) (by omega) h))
  | right a ih =>
    rw [Expr.eval,Expr.eval,cut_right,cut_right]
    exact congrArg Tree.right (ih (k+1) (weaker (k:=k+(depth a+1)) (by omega) h))
  | ifNil c a b hc ha hb =>
    let bound := k+max (depth c+1) (max (depth a) (depth b))
    have s := hc 1 (weaker (k:=bound) (by dsimp only [bound]; omega) h)
    have x := ha k (weaker (k:=bound) (by dsimp only [bound]; omega) h)
    have y := hb k (weaker (k:=bound) (by dsimp only [bound]; omega) h)
    cases u : c.eval xs <;> cases v : c.eval ys <;>
      simp only [u,v,truncate] at s <;> simp only [Expr.eval,u,v] <;> first | assumption | cases s

private theorem unary_truncate (d a b : Nat) (ha : d≤a) (hb : d≤b) :
    truncate d (PrimitiveSource.nat a)=truncate d (PrimitiveSource.nat b) := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    cases a with
    | zero => omega
    | succ a => cases b with
      | zero => omega
      | succ b => simp only [PrimitiveSource.nat, truncate, ih a b (by omega) (by omega)]

/-- The same instruction language can test an unbounded input against zero:
only the outer constructor matters in this case. -/
theorem can_test_zero : ∃ p : Expr, ∀ n : Nat, p.eval [PrimitiveSource.nat n] =
    (if n=0 then Tree.pair .nil .nil else Tree.nil) := by
  refine ⟨.ifNil (.var 0) (.pair .nil .nil) .nil,?_⟩
  intro n
  cases n <;> rfl

/-- The false and true outputs already differ at depth one. For every fixed
expression, inputs (d,d) and (d,d+1) agree beyond everything it inspects. -/
theorem no_single_unary_equality : ¬ ∃ p : Expr, ∀ a b : Nat,
    p.eval [PrimitiveSource.nat a, PrimitiveSource.nat b] =
      (if a=b then Tree.pair .nil .nil else Tree.nil) := by
  rintro ⟨p,checks⟩
  let d := 1+depth p
  have h : agree d [PrimitiveSource.nat d,PrimitiveSource.nat d]
      [PrimitiveSource.nat d,PrimitiveSource.nat (d+1)] := by
    intro i
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => exact unary_truncate d d (d+1) (by omega) (by omega)
      | succ i => rfl
  have bad := dependence p 1 _ _ h
  rw [checks,checks] at bad
  simp [truncate] at bad
end PrimitiveTree.Locality
#print axioms PrimitiveTree.Locality.no_single_unary_equality
