import PrimitiveSourceRepair
import PrimitiveOrdinaryDerive
namespace PrimitiveOrdinary
open PrimitiveSource
open PrimitiveTree (Expr)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
ordinary_certificate checkedRaw for (@OperationalCheckedTour.step) using [repair_step]
ordinary_certificate checkedStart for (@OperationalCheckedTour.start) using []
end PrimitiveOrdinary
