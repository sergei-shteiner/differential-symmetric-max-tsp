import PrimitiveCenterSeedCode
import PrimitiveCenterOutputsCode
import PrimitiveSourcePublic

namespace PrimitiveSource
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem center_program_from_factor (factor : tree_code_for (@OperationalCenterFactor.step)) :
    tree_code_for (@OperationalCenterProgram.step) := by
  derive_primitive_with [center_seed_code,factor,center_out_code]

theorem rational_center_from_factor (factor : tree_code_for (@OperationalCenterFactor.step)) :
    tree_code_for (@OperationalRationalCenter.step) := by
  derive_primitive_with [chart_code,center_program_from_factor factor]

end PrimitiveSource
#print axioms PrimitiveSource.rational_center_from_factor
