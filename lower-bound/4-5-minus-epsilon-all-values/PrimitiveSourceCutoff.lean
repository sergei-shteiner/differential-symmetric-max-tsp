import PrimitiveSourceDerive
import OperationalInputCutoff

namespace PrimitiveSource
open PrimitiveTree (Expr)
instance : Codec OperationalInputCutoff.State := ⟨fun
  | .inspectLimit m n => node 0 [encode m, encode n]
  | .inspectSize m n => node 1 [encode m, encode n]
  | .done b => node 2 [encode b]⟩

set_option maxHeartbeats 1000000 in
theorem cutoff_step : ∃ p : Expr, ∀ s : OperationalInputCutoff.State,
    p.eval [encode s] = encode (OperationalInputCutoff.step s) := by derive_primitive
#print axioms cutoff_step
end PrimitiveSource
