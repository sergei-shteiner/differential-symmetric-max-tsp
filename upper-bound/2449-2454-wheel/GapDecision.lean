import Std

/-!
A deterministic decision rule from a differential tour guarantee. All values
use integers; for the 32/5 wheel one unit of tour reward is represented by 5.
The source promise, tour encoding and runtime are not axioms of this file.
-/

namespace GapDecision

def accepts (cities gap error score : Int) : Bool :=
  decide (2 * cities - gap + 2 * error < 2 * score)

/-- Separation assuming a feasible maximisation output with differential p/q.
On YES instances the encoding has maximum at least cities-error. -/
theorem yes {p q cities gap error score lo hi : Int}
    (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ q)
    (hl : 0 ≤ lo) (high : cities - error ≤ hi)
    (quality : p * (hi-lo) ≤ q * (score-lo))
    (room : (q-p) * cities + (q-p) * cities + (p+q) * error + (p+q) * error < q*gap) :
    accepts cities gap error score = true := by
  apply decide_eq_true
  have hy := Int.mul_le_mul_of_nonneg_left high hp
  have hlo := Int.mul_nonneg (show 0 ≤ q-p by omega) hl
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul] at hy hlo quality room
  by_cases good : 2 * cities - gap + 2 * error < 2 * score
  · exact good
  · have bad : 2 * score ≤ 2 * cities - gap + 2 * error := by omega
    have hb := Int.mul_le_mul_of_nonneg_left bad (show 0 ≤ q by omega)
    simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm q 2] at hb
    omega

/-- NO decoding bounds every feasible output, regardless of how it was found. -/
theorem no {cities gap error score violations : Int}
    (sound : gap ≤ 2 * violations + 2 * error)
    (reward : score = cities - violations) :
    accepts cities gap error score = false := by
  apply decide_eq_false
  omega

/-- Here aE is the leading scaled city count and R the scaled overhead.
Integer slack of at least one suffices for any fixed ratio above threshold. -/
theorem budget {a D E R A p q : Int}
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hR : 0 ≤ R) (hp : 0 ≤ p) (hpq : p ≤ q)
    (threshold : 1 ≤ q*D - ((q-p)*a + (q-p)*a))
    (tiny : q*R + q*R + q*A + q*A + q*A + q*A < E) :
    (q-p)*(a*E+R) + (q-p)*(a*E+R) + (p+q)*A + (p+q)*A < q*(D*E) := by
  have h := Int.mul_le_mul_of_nonneg_right threshold hE
  have hr := Int.mul_nonneg hp hR
  have ha := Int.mul_le_mul_of_nonneg_right hpq hA
  simp only [Int.one_mul, Int.sub_mul, Int.add_mul, Int.mul_assoc] at h
  simp only [Int.mul_add, Int.sub_mul, Int.add_mul]
  omega

theorem original_margin (p q : Int) (strict : 497*q < 498*p) :
    1 ≤ q*1 - ((q-p)*249 + (q-p)*249) := by omega

theorem stronger_margin (p q : Int) (strict : 2449*q < 2454*p) :
    1 ≤ q*5 - ((q-p)*1227 + (q-p)*1227) := by omega

/-- Explicit ample fixed-parameter choices for the new reduction. There are
3E/d circles; e bounds the number of source violations on a YES instance.
Use d ≥ 360q and source error at most 1/(80q). Small E < 40q can be solved
exactly since q is fixed. -/
theorem explicit_budget {d q E circles e : Int}
    (hq : 0 < q) (hw : 0 ≤ circles) (incidences : d * circles = 3 * E)
    (d_large : 360*q ≤ d) (E_large : 40*q ≤ E) (noise : 80*(q*e) ≤ E) :
    let R := 5*(3*circles+1)
    let A := 5*e
    q*R + q*R + q*A + q*A + q*A + q*A < E := by
  have hwheel := Int.mul_le_mul_of_nonneg_right d_large hw
  rw [incidences, Int.mul_assoc] at hwheel
  dsimp
  rw [Int.mul_add, Int.mul_one]
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm q 5,
    Int.mul_left_comm q 3, Int.mul_one, Int.mul_comm q 5]
  omega

/-- The five-times-scaled exact city count follows from the Hybrid equation
count of the five-contact, 32-vertex wheel and the gadget interface. -/
theorem size_64 (N binary E circles : Int) (h : 10*binary = 273*E)
    (cities : N = 8*binary+27*E+3*circles+1) :
    5*N = 1227*E+5*(3*circles+1) := by omega

theorem strict_improvements :
    2449 * 498 < 497 * 2454 ∧ 497 * 2634 < 2629 * 498 := by decide

end GapDecision
