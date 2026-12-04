import PrimitiveSourceLargeCodecs
import PrimitiveSourceSpec
import PrimitiveCenterChartCode

namespace PrimitiveSource
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem seed_eq_code : tree_code_for (@OperationalCenterSeedCell.eqStep) := by
  derive_primitive_with []

theorem seed_cell_code : tree_code_for (@OperationalCenterSeedCell.step) := by
  derive_primitive_with [seed_eq_code]

theorem center_seed_code : tree_code_for (@OperationalCenterSeed.step) := by
  derive_primitive_with [seed_cell_code, city_names_code]

end PrimitiveSource
#print axioms PrimitiveSource.center_seed_code
