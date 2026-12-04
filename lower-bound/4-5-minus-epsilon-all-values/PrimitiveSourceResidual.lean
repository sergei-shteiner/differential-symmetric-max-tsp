import PrimitiveSourceLargeCodecs
namespace PrimitiveSource
open PrimitiveTree (Expr)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem residual_step : ∃ p : Expr, ∀ s : OperationalResidualTables.State,
    p.eval [encode s]=encode (OperationalResidualTables.step s) := by derive_primitive
#print axioms residual_step
end PrimitiveSource
