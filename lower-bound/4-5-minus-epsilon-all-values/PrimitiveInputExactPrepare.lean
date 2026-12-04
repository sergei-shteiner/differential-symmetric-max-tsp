import PrimitiveInputExactCodec
namespace PrimitiveSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem exact_prepare : ∃ p : PrimitiveTree.Expr, ∀ (n : Nat) (s : OperationalBitsPrepare.State n), p.eval [encode n,encode s] = encode (OperationalBitsPrepare.step s) := by derive_primitive
end PrimitiveSource
#print axioms PrimitiveSource.exact_prepare
