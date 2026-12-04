import PrimitiveInputExactCodec
namespace PrimitiveSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem exact_add : ∃ p : PrimitiveTree.Expr, ∀ s : OperationalBitsAdd.State, p.eval [encode s] = encode (OperationalBitsAdd.step s) := by derive_primitive
end PrimitiveSource
#print axioms PrimitiveSource.exact_add
