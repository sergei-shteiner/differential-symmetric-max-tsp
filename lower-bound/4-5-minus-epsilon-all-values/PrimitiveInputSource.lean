import PrimitiveInputLayout
import PrimitiveSourceCodec

/-! Agreement of the external packet layout with the codecs used to
compile source operations. City bounds and validity proofs are erased. -/
namespace PrimitiveSource
open RationalBitPreparation (Fraction)

instance : Codec Fraction := ⟨fun f => node 0 [encode f.negative, encode f.num, encode f.den]⟩
end PrimitiveSource

namespace PrimitiveInput
open PrimitiveSource (Codec encode)
open PrimitiveTree (Tree)
open OrdinaryRationalExactWork (Input)

theorem unary_source (n : Nat) : unary n = PrimitiveSource.nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unary,PrimitiveSource.nat,ih]

theorem flag_source (b : Bool) : flag b = encode b := by cases b <;> rfl

theorem chain_source {α} [Codec α] (f : α → Tree) (hf : ∀ a, f a=encode a) (xs : List α) :
    chain f xs = encode xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change Tree.pair (f a) (chain f xs) = .pair (encode a) (encode xs)
    rw [hf,ih]

theorem fraction_source (q : RationalBitPreparation.Fraction) : fraction q = encode q := by
  change _ = .pair .nil (.pair (encode q.negative) (.pair (encode q.num) (.pair (encode q.den) .nil)))
  simp only [fraction,flag_source,chain_source flag flag_source]

theorem cell_source {n} (x : OrdinaryRationalExactWork.Key n × RationalBitPreparation.Fraction) :
    cell x = encode x := by
  change _ = Tree.pair (.pair (PrimitiveSource.nat _) (PrimitiveSource.nat _)) (encode x.2)
  simp only [cell,unary_source,fraction_source]

theorem argument_source {n} (data : Input n) : argument data = encode (n,data) := by
  change _ = .pair (PrimitiveSource.nat _) (encode data)
  simp only [argument,unary_source,chain_source cell cell_source]
end PrimitiveInput
#print axioms PrimitiveInput.argument_source
