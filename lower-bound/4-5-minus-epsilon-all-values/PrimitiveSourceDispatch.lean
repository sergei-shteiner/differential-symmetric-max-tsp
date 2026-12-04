import PrimitiveSourcePublic
import PrimitiveSourceRepair
import PrimitiveSourceResidual
import PrimitiveInputExactPrepare

namespace PrimitiveSource
open PrimitiveTree (Expr)
open Operational751Verified (parts State)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000

private theorem centerFrame (h : CenterCode) : ∃ p : Expr,
    ∀ (n : Nat) (s : (OperationalPublic751.center n).Frame),
      p.eval [encode n,encode s]=encode ((OperationalPublic751.center n).step s) := by
  derive_primitive_with [h]

private theorem gridStep (h : CenterCode) : ∃ p : Expr,
    ∀ (n : Nat) (s : Operational751Remaining.GridState OperationalPublic751.center n),
      p.eval [encode n,encode s]=encode (Operational751Remaining.gridStep OperationalPublic751.center s) := by
  derive_primitive_with [centerFrame h,exact_prepare,residual_step]

private theorem gridFrame (h : CenterCode) : ∃ p : Expr,
    ∀ (n : Nat) (s : (parts.grid n).Frame),
      p.eval [encode n,encode s]=encode ((parts.grid n).step s) := by
  derive_primitive_with [gridStep h]

private theorem ordinaryFrame (h : OrdinaryCode) : ∃ p : Expr,
    ∀ (n : Nat) (s : (parts.ordinary n).Frame),
      p.eval [encode n,encode s]=encode ((parts.ordinary n).step s) := by
  derive_primitive_with [h]

private theorem smallFrame : ∃ p : Expr, ∀ (n : Nat) (s : (parts.small n).Frame),
    p.eval [encode n,encode s]=encode ((parts.small n).step s) := by
  derive_primitive_with [exact_step,exact_start]

private theorem repairFrame : ∃ p : Expr, ∀ (n : Nat) (s : (parts.repair n).Frame),
    p.eval [encode n,encode s]=encode ((parts.repair n).step s) := by
  derive_primitive_with [repair_step]

theorem public_advance_of_leaves (center : CenterCode) (ordinary : OrdinaryCode) :
    ∃ p : Expr, ∀ (n : Nat) (s : State n),
      p.eval [encode n,encode s]=encode (Operational751Verified.advance s) := by
  derive_primitive_with [cutoff_step,smallFrame,gridFrame center,ordinaryFrame ordinary,repairFrame]

end PrimitiveSource
#print axioms PrimitiveSource.public_advance_of_leaves
