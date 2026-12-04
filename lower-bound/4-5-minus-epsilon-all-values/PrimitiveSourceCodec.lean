import PrimitiveTree
import Lean

/-! Logical encodings used to state agreement with the source program. The encoder
specifies the representation of an existing value; it is not called by a transition. -/
namespace PrimitiveSource
open PrimitiveTree (Tree)

class Codec (α : Type) where
  encode : α → Tree

export Codec (encode)

def nat : Nat → Tree | 0 => .nil | n+1 => .pair .nil (nat n)
instance : Codec Nat := ⟨nat⟩
instance : Codec Bool := ⟨fun | false => .nil | true => .pair .nil .nil⟩
instance : Codec Unit := ⟨fun _ => .nil⟩
instance : Codec (Fin n) := ⟨fun x => nat x.val⟩
instance [Codec α] {p : α → Prop} : Codec (Subtype p) := ⟨fun x => encode x.val⟩
instance [Codec α] [Codec β] : Codec (α × β) := ⟨fun (a,b) => .pair (encode a) (encode b)⟩

def list [Codec α] : List α → Tree | [] => .nil | x::xs => .pair (encode x) (list xs)
instance [Codec α] : Codec (List α) := ⟨list⟩

def node (tag : Nat) (fields : List Tree) : Tree := .pair (nat tag) (fields.foldr Tree.pair .nil)
instance {α : Type} {β : α → Type} [Codec α] [∀ a, Codec (β a)] : Codec (Sigma β) :=
  ⟨fun ⟨a,b⟩ => node 0 [encode a,encode b]⟩
instance [Codec α] : Codec (Option α) := ⟨fun | none => node 0 [] | some x => node 1 [encode x]⟩
instance [Codec α] [Codec β] : Codec (Sum α β) := ⟨fun | .inl x => node 0 [encode x] | .inr y => node 1 [encode y]⟩
instance : Codec Int := ⟨fun | .ofNat n => node 0 [nat n] | .negSucc n => node 1 [nat n]⟩

end PrimitiveSource
