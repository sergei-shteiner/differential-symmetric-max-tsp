import PrimitiveOptimizeScan
import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec
namespace PrimitiveSource
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000
theorem decode_step : tree_code_for (@OperationalCenterDecode.step) := by derive_primitive_with [names_step]
theorem witness_step : tree_code_for (@OperationalCenterWitness.step) := by derive_primitive_with [indexed_step, decode_step]
theorem update_step : tree_code_for (@OperationalCenterCycleUpdate.step) := by derive_primitive_with [c_cell_step]
theorem cancel_step : tree_code_for (@OperationalCenterCancellations.step) := by derive_primitive_with [witness_step, update_step]
end PrimitiveSource
