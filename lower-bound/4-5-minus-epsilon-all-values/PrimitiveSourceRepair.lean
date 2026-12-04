import PrimitiveSourceLargeCodecs
namespace PrimitiveSource
open PrimitiveTree (Expr)
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem repair_step : ∃ p : Expr, ∀ s : OperationalRepairMachine.State,
    p.eval [encode s]=encode (OperationalRepairMachine.step s) := by derive_primitive
#print axioms repair_step
end PrimitiveSource
