import PrimitiveOptimizeWitness

/-! Primitive constructor programs for the complete signed scaling loop and
factor stage. All nested residual searches and cycle updates have certified
implementations in the imported modules. -/
namespace PrimitiveSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000

theorem optimize_step : tree_code_for (@OperationalCenterOptimize.step) := by
  derive_primitive_with [reprice_step, cancel_step]

theorem factor_step : tree_code_for (@OperationalCenterFactor.step) := by
  derive_primitive_with [optimize_step, radius_step]
end PrimitiveSource
#print axioms PrimitiveSource.optimize_step
#print axioms PrimitiveSource.factor_step
