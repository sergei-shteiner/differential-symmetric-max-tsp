import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec

namespace PrimitiveSource
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem center_lookup_code : tree_code_for (@OperationalCenterLookup.step) := by
  derive_primitive_with []

theorem center_read_cost : tree_code_for (@OperationalCenterPriceTable.originalStep) := by
  derive_primitive_with []

theorem center_price_code : tree_code_for (@OperationalCenterPriceTable.step) := by
  derive_primitive_with [center_lookup_code, center_read_cost]

theorem center_mass_code : tree_code_for (@OperationalCenterPriceTable.massStep) := by
  derive_primitive_with [center_lookup_code]

end PrimitiveSource
#print axioms PrimitiveSource.center_mass_code
