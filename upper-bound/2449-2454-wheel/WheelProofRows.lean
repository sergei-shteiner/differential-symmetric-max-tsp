import WheelProofPeriod
import WheelEntropy

/-! Recheck the eight 6.5 witness vectors directly on the very rational
matrices used by the graph-cut theorem. The multiplier `t^(2k)` cancels
the normalization of the two marked transfers in each period. -/
namespace WheelProofRows
open Finset WheelProofCircle WheelProofPeriod
open scoped BigOperators
open WheelEntropy (Row scale spectralScale)

def t (r : Row) := NNRat.divNat r.t scale
def z (r : Row) := NNRat.divNat r.z scale
def y (r : Row) := NNRat.divNat r.y scale
def eigen (r : Row) := NNRat.divNat r.l spectralScale
def scaledEigen (r : Row) := eigen r * (t r) ^ (2*r.k)
def vector (r : Row) : Vec := fun b => if b then (r.v : ℚ≥0) else scale

def rowEntry (r : Row) (i : Bool) := act (prod (entry (t r) (z r) 2 r.k) wheel65) (vector r) i

local instance (a b : ℚ≥0) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable ((a:ℚ) ≤ (b:ℚ)))

def check (r : Row) : Bool := decide (r.k ≤ 2 ∧ 0 < t r ∧ t r ≤ 1 ∧
  0 < z r ∧ 0 < y r ∧ 0 < eigen r ∧ 0 < vector r false ∧ 0 < vector r true ∧
  rowEntry r false ≤ scaledEigen r * vector r false ∧ rowEntry r true ≤ scaledEigen r * vector r true)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem all_rows : WheelEntropy.rows.all check = true := by with_unfolding_all rfl

theorem row_trace (r : Row) (hr : r ∈ WheelEntropy.rows) (a : ℕ) :
    (∑ b : Bool, matProduct
        (fun i => entry (t r) (z r) 2 r.k (decide (i ∈ marks (rep wheel65 a)))) b b) ≤
      2 * scaledEigen r ^ a := by
  have h := List.all_eq_true.mp all_rows r hr
  unfold check at h
  have hs := of_decide_eq_true h
  apply perron_period (entry (t r) (z r) 2 r.k) wheel65 (vector r) (scaledEigen r)
  · rintro (_ | _); exact hs.2.2.2.2.2.2.1; exact hs.2.2.2.2.2.2.2.1
  · rintro (_ | _); exact hs.2.2.2.2.2.2.2.2.1; exact hs.2.2.2.2.2.2.2.2.2

/-- For a nonempty wheel, `2n` is forced to be `11(a+1)` by the actual
label bijection. This is the unscaled product used by the entropy step. -/
theorem row_cut (r : Row) (hr : r ∈ WheelEntropy.rows) (a n j : ℕ)
    (e : Fin (rep wheel65 (a+1)).length ≃ WheelProofMatching.Slots n) :
    z r ^ j * ((2*n).choose j : ℚ≥0) * y r ^ j * t r ^ ((2-r.k)*(a+1)) *
      (WheelProofCuts.failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))).card ≤
      2 * Fintype.card (Equiv.Perm (WheelProofMatching.Slots n)) *
        (1+2*(t r)^2*y r+(y r)^2)^n * (eigen r)^(a+1) := by
  have flag := List.all_eq_true.mp all_rows r hr
  unfold check at flag
  have hs := of_decide_eq_true flag
  have hk : r.k ≤ 2 := hs.1
  have ht : 0 < t r := hs.2.1
  have hcap : t r ≤ 1 := hs.2.2.1
  have h := circle_cut_bound (m := (rep wheel65 (a+1)).length-1) (j := j) e
    (marks (rep wheel65 (a+1))) (wheel_sizes (a+1)).2.1 hk (t r) (y r) (z r) hcap
  have raw := h.trans (mul_le_mul_left' (row_trace r hr (a+1)) _)
  let gain := ((t r)^(2*r.k))^(a+1)
  have pos : 0 < gain := by
    change (0 : ℚ) < ((t r : ℚ)^(2*r.k))^(a+1)
    exact pow_pos (pow_pos (show (0:ℚ) < t r from ht) _) _
  have eexp : (2+r.k)*(a+1) = (2-r.k)*(a+1) + (2*r.k)*(a+1) := by
    rw [← Nat.add_mul]; congr 1; omega
  have ep : t r ^ ((2+r.k)*(a+1)) = t r ^ ((2-r.k)*(a+1)) * gain := by
    rw [eexp, pow_add, pow_mul (t r) (2*r.k) (a+1)]
  rw [ep, scaledEigen, mul_pow] at raw
  let bad := (WheelProofCuts.failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))).card
  let P := (Fintype.card (Equiv.Perm (WheelProofMatching.Slots n)) : ℚ≥0)
  let C := ((2*n).choose j : ℚ≥0)
  let Q := (1+2*(t r)^2*y r+(y r)^2)^n
  have bound : (z r ^ j * C * y r ^ j * t r ^ ((2-r.k)*(a+1)) * bad)*gain ≤
      (2 * P * Q * eigen r ^ (a+1))*gain := by
    change z r^j * (C*y r^j*(t r^((2-r.k)*(a+1))*gain)*bad) ≤ P*Q*(2*(eigen r^(a+1)*gain)) at raw
    calc
      _ = z r^j * (C*y r^j*(t r^((2-r.k)*(a+1))*gain)*bad) := by ring
      _ ≤ _ := raw
      _ = _ := by ring
  change (_ : ℚ) ≤ _
  exact le_of_mul_le_mul_right (show (_ : ℚ) * _ ≤ _ * _ from bound) (show (0 : ℚ) < _ from pos)

end WheelProofRows
