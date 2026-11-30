import WheelProofPeriod
import Wheel64

/-! Spectral witnesses on the actual, contact-scaled transfer matrices of
the 32/5 wheel. Only ordinary disagreements receive the high-mode factor. -/
namespace WheelRows64
open Finset WheelProofCircle WheelProofPeriod
open scoped BigOperators
open WheelEntropy (scale spectralScale)
open Wheel64 (Row)

def entry64 (t z γ : ℚ≥0) (k : ℕ) (mark x y : Bool) :=
  entry t z 4 k mark x y * (if !mark && decide (x ≠ y) then γ else 1)

def t (r : Row) := NNRat.divNat r.t scale
def z (r : Row) := NNRat.divNat r.z scale
def y (r : Row) := NNRat.divNat r.y scale
def tilt (r : Row) := NNRat.divNat r.tilt scale
def eigen (r : Row) := NNRat.divNat r.bound spectralScale
def gamma (r : Row) := if r.regime = .high then NNRat.divNat 961 1024 else 1
def scaledEigen (r : Row) := eigen r * (t r)^(5*r.k)
def vector (r : Row) : Vec := fun b => if b then (r.vector : ℚ≥0) else scale

def rowEntry (r : Row) (i : Bool) :=
  act (prod (entry64 (t r) (z r) (gamma r) r.k) wheel64) (vector r) i

local instance (a b : ℚ≥0) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable ((a:ℚ) ≤ (b:ℚ)))

def parameterCheck (r : Row) : Bool := decide (
    r.k ≤ 4 ∧ 0 < t r ∧ t r ≤ 1 ∧ tilt r ≤ 1 ∧ (r.regime = .low ∨ tilt r = 1))

theorem all_parameters : Wheel64.rows.all parameterCheck = true := by with_unfolding_all rfl

theorem parameters (r : Row) (hr : r ∈ Wheel64.rows) :
    r.k ≤ 4 ∧ 0 < t r ∧ t r ≤ 1 ∧ tilt r ≤ 1 ∧ (r.regime = .low ∨ tilt r = 1) := by
  have flag := List.all_eq_true.mp all_parameters r hr
  unfold parameterCheck at flag
  exact of_decide_eq_true flag

def check (r : Row) : Bool := decide (
  0 < vector r false ∧ 0 < vector r true ∧
  rowEntry r false ≤ scaledEigen r * vector r false ∧ rowEntry r true ≤ scaledEigen r * vector r true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem all_rows : Wheel64.rows.all check = true := by with_unfolding_all rfl

theorem row_trace (r : Row) (hr : r ∈ Wheel64.rows) (a : ℕ) :
    (∑ b : Bool, matProduct (fun i => entry64 (t r) (z r) (gamma r) r.k
      (decide (i ∈ marks (rep wheel64 a)))) b b) ≤ 2 * scaledEigen r ^ a := by
  have flag := List.all_eq_true.mp all_rows r hr
  unfold check at flag
  have h := of_decide_eq_true flag
  apply perron_period (entry64 (t r) (z r) (gamma r) r.k) wheel64 (vector r) (scaledEigen r)
  · rintro (_ | _); exact h.1; exact h.2.1
  · rintro (_ | _); exact h.2.2.1; exact h.2.2.2

end WheelRows64
