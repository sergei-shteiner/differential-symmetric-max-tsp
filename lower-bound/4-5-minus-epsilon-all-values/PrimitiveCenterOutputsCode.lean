import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec
import PrimitiveCenterPriceCode
import PrimitiveCenterChartCode

namespace PrimitiveSource
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem center_final_code : tree_code_for (@OperationalCenterFinal.step) := by
  derive_primitive_with [center_price_code, center_read_cost, center_lookup_code]

theorem center_out_code : tree_code_for (@OperationalCenterOutputs.step) := by
  derive_primitive_with [center_final_code, city_names_code, center_mass_code]

end PrimitiveSource
#print axioms PrimitiveSource.center_out_code
