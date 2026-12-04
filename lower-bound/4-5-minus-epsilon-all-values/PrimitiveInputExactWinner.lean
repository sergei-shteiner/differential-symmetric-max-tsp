import PrimitiveInputExactCodec
namespace PrimitiveSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem exact_winner : ∃ p : PrimitiveTree.Expr, ∀ s : OperationalTourWinner.State, p.eval [encode s] = encode (OperationalTourWinner.step s) := by derive_primitive
end PrimitiveSource
#print axioms PrimitiveSource.exact_winner
