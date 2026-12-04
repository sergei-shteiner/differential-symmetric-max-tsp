import PrimitiveOutput

namespace PrimitiveOutput
open PrimitiveTree (Tree)
open PrimitiveSource (encode)

theorem parse_unique (x y : Tree) (a b : List Bool) (eq : tags x++a=tags y++b) : x=y ∧ a=b := by
  induction x generalizing y a b with
  | nil => cases y <;> simp_all [tags]
  | pair l r il ir =>
    cases y with
    | nil => simp [tags] at eq
    | pair u v =>
      simp only [tags,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at eq
      obtain ⟨hl,rest⟩ := il u _ _ eq
      obtain ⟨hr,tail⟩ := ir v _ _ rest
      exact ⟨by rw [hl,hr],tail⟩

private theorem nat_injective (x y : Nat) (eq : PrimitiveSource.nat x=PrimitiveSource.nat y) : x=y := by
  induction x generalizing y with
  | zero => cases y <;> simp_all [PrimitiveSource.nat]
  | succ x ih => cases y with
    | zero => simp [PrimitiveSource.nat] at eq
    | succ y => simp [PrimitiveSource.nat] at eq; exact congrArg Nat.succ (ih y eq)

theorem tour_injective (xs ys : List Nat) (eq : tags (encode xs) = tags (encode ys)) : xs=ys := by
  have pair := (parse_unique _ _ [] [] (by simpa using eq)).1
  clear eq
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      change Tree.pair (PrimitiveSource.nat a) (encode xs) = Tree.pair (PrimitiveSource.nat b) (encode ys) at pair
      obtain ⟨first,tail⟩ := Tree.pair.inj pair
      exact congrArg₂ List.cons (nat_injective a b first) (ih ys tail)
end PrimitiveOutput
#print axioms PrimitiveOutput.tour_injective
