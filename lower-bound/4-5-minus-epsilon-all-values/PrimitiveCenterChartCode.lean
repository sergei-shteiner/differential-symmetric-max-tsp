import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec

namespace PrimitiveSource
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem city_names_code : tree_code_for (@OperationalCityNames.step) := by
  derive_primitive_with []

theorem chart_code : tree_code_for (@OperationalCenterChart.step) := by
  derive_primitive_with [city_names_code]

end PrimitiveSource
#print axioms PrimitiveSource.chart_code
