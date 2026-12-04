import PrimitiveInputExactCodec
namespace PrimitiveSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem exact_step : ∃ p : PrimitiveTree.Expr, ∀ (n : Nat) (s : OperationalExact751.State n), p.eval [encode n,encode s] = encode (OperationalExact751.step s) := by derive_primitive
end PrimitiveSource
#print axioms PrimitiveSource.exact_step
