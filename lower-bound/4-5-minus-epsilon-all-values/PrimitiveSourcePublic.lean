import PrimitiveSourcePublicCodecs
import PrimitiveSourceCompose
import PrimitiveInputExactStep
import PrimitiveInputExactStart

/-! Primitive implementations of the public dispatcher, its stopping test and
its concrete leaf adapters. The final composition consumes certificates for
the rational centering step and the concrete ordinary tour step. -/
namespace PrimitiveSource
open PrimitiveTree (Expr)
open OrdinaryRationalExactWork (Input)
open OrdinaryTourBitWork (Matrix)
open Operational751Verified (parts State)
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 100000

def view {n} : State n → List (List Nat)
  | .done t => [t]
  | _ => []

theorem public_initial : ∃ p : Expr, ∀ (n : Nat) (x : Input n),
    p.eval [encode n,encode x] = encode (Operational751Verified.initial x) := by derive_primitive_with []

theorem public_view : ∃ p : Expr, ∀ (n : Nat) (s : State n),
    p.eval [encode n,encode s] = encode (view s) := by derive_primitive

abbrev CenterCode := ∃ p : Expr, ∀ (n d : Nat) (s : OperationalRationalCenter.State n),
    p.eval [encode n,encode d,encode s] = encode (OperationalRationalCenter.step d s)
abbrev OrdinaryCode := ∃ p : Expr, ∀ (n : Nat) (m : Matrix) (s : OperationalOddParity.State OperationalOrdinaryProgram.even n m),
    p.eval [encode n,encode m,encode s] = encode (OperationalOddParity.step OperationalOrdinaryProgram.even n m s)

end PrimitiveSource
