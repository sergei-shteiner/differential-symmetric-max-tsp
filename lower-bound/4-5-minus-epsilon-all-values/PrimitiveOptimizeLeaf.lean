import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec
namespace PrimitiveSource
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000
theorem lookup_step : tree_code_for (@OperationalCenterLookup.step) := by derive_primitive
theorem get_step : tree_code_for (@OperationalCenterInputGet.step) := by derive_primitive_with [lookup_step]
theorem arc_step : tree_code_for (@OperationalCenterResidualArc.step) := by derive_primitive_with [lookup_step]
theorem price_step : tree_code_for (@OperationalCenterPathPrice.step) := by derive_primitive_with [arc_step]
theorem c_cell_step : tree_code_for (@OperationalCenterCycleCell.step) := by derive_primitive
theorem names_step : tree_code_for (@OperationalCenterNameTable.step) := by derive_primitive_with [lookup_step]
theorem reprice_step : tree_code_for (@OperationalCenterReprice.step) := by derive_primitive
theorem radius_step : tree_code_for (@OperationalCenterRadius.step) := by derive_primitive
end PrimitiveSource
