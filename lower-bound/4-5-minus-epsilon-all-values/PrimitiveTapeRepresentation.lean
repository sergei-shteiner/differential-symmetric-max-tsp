import PrimitiveElementary
import PrimitivePrintCodec

/-! The two external alphabets have fixed-size, faithful tree encodings.
Their list encodings have linear size, even if measured without sharing. -/
namespace PrimitiveTapeRepresentation
open PrimitiveTree (Tree)
open PrimitiveSource (Codec encode)
open PrimitiveOutput (tags)

private theorem list_faithful {α} [Codec α]
    (single : Function.Injective (encode (α:=α))) :
    Function.Injective (encode (α:=List α)) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil => contradiction
    | cons b ys =>
      change Tree.pair (encode a) (encode xs) = Tree.pair (encode b) (encode ys) at h
      obtain ⟨hl,hr⟩ := Tree.pair.inj h
      exact congrArg₂ List.cons (single hl) (ih hr)

private theorem list_size {α} [Codec α] {C : Nat}
    (symbol : ∀ a : α, (tags (encode a)).length+1 ≤ C) (xs : List α) :
    xs.length+1 ≤ (tags (encode xs)).length ∧ (tags (encode xs)).length ≤ C*xs.length+1 := by
  induction xs with
  | nil => change 1≤1 ∧ 1≤C*0+1; simp
  | cons a xs ih =>
    change xs.length+1+1 ≤ (tags (.pair (encode a) (encode xs))).length ∧
      (tags (.pair (encode a) (encode xs))).length ≤ C*(xs.length+1)+1
    have := symbol a
    simp only [tags,List.length_cons,List.length_append,Nat.mul_succ]
    omega

private theorem bit_faithful : Function.Injective (encode (α:=Bool)) := by
  intro a b eq
  cases a <;> cases b <;> first | rfl | contradiction

private def recoverToken (t : Tree) : PrimitiveInput.Token :=
  match t.left with
  | .nil => .empty
  | .pair _ .nil => .join
  | .pair _ (.pair ..) =>
    match t.right.left with
    | .nil => .bit false
    | .pair .. => .bit true

private theorem token_faithful : Function.Injective (encode (α:=PrimitiveInput.Token)) := by
  apply Function.LeftInverse.injective (g := recoverToken)
  intro x
  cases x with
  | empty => rfl
  | join => rfl
  | bit b => cases b <;> rfl

theorem input_faithful : Function.Injective (encode (α:=List PrimitiveInput.Token)) :=
  list_faithful token_faithful

theorem output_faithful : Function.Injective (encode (α:=List Bool)) :=
  list_faithful bit_faithful

theorem input_size (wire : List PrimitiveInput.Token) :
    wire.length+1 ≤ (tags (encode wire)).length ∧
    (tags (encode wire)).length ≤ 12*wire.length+1 :=
  list_size (by intro a; cases a with | empty => decide | join => decide | bit b => cases b <;> decide) wire

theorem output_size (bits : List Bool) :
    bits.length+1 ≤ (tags (encode bits)).length ∧
    (tags (encode bits)).length ≤ 4*bits.length+1 :=
  list_size (by intro b; cases b <;> decide) bits

/-- The output value of the primitive execution determines the tour itself. -/
theorem output_tour_faithful {xs ys : List Nat}
    (h : encode (tags (encode xs)) = encode (tags (encode ys))) : xs=ys :=
  PrimitiveOutput.tour_injective xs ys (output_faithful h)

/-- Size of the fully expanded output value of the primitive execution. -/
theorem output_tour_size {n : Nat} {xs : List Nat} (perm : xs.Perm (List.range n)) :
    (tags (encode (tags (encode xs)))).length ≤ 4*((2*n+2)*n+1)+1 := by
  apply (output_size (tags (encode xs))).2.trans
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 (PrimitiveOutput.tour_size perm)) 1

end PrimitiveTapeRepresentation
#print axioms PrimitiveTapeRepresentation.input_size
#print axioms PrimitiveTapeRepresentation.output_tour_faithful
