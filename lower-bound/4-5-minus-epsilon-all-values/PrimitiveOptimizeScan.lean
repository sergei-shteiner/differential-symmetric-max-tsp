import PrimitiveOptimizeLeaf
import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec
namespace PrimitiveSource
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000
theorem extend_step : tree_code_for (@OperationalCenterExtend.step) := by derive_primitive_with [price_step]
theorem row_step : tree_code_for (@OperationalCenterScanRow.step) := by derive_primitive_with [extend_step]
theorem cycle_scan_step : tree_code_for (@OperationalCenterCycleScan.step) := by derive_primitive_with [row_step]
theorem concrete_step : tree_code_for (@OperationalCenterConcrete.step) := by derive_primitive_with [cycle_scan_step]
theorem indexed_step : tree_code_for (@OperationalCenterIndexedScan.step) := by derive_primitive_with [concrete_step]
end PrimitiveSource
