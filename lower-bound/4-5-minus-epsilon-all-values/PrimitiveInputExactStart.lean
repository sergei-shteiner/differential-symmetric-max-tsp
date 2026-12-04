import PrimitiveInputExactCodec
namespace PrimitiveSource
theorem exact_start : ∃ p : PrimitiveTree.Expr, ∀ (n : Nat) (a : OrdinaryRationalExactWork.Input n),
    p.eval [encode n,encode a] = encode (OperationalExact751.start a) := by derive_primitive
end PrimitiveSource
#print axioms PrimitiveSource.exact_start
