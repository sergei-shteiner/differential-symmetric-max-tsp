import Std

namespace MeanPatching

/-- After putting the two affine bounds in common integer units, delta is
    the signed displacement of the mean from the intersection. The ordinary
    tour gives the value at the intersection; the patched tour has the
    greater slope. The comparison covers both signs, including equality. -/
theorem envelope (A target base delta shortSlope patchSlope : Int)
    (nonneg : 0 ≤ shortSlope) (slope : shortSlope ≤ patchSlope)
    (ordinary : base ≤ A) (patched : base+patchSlope*delta ≤ A)
    (desired : target ≤ base+shortSlope*delta) : target ≤ A := by
  by_cases positive : 0 ≤ delta
  · have h := Int.mul_le_mul_of_nonneg_right slope positive
    omega
  · have h := Int.mul_le_mul_of_nonneg_left (show delta ≤ 0 by omega) nonneg
    simp at h
    omega

/-- Multiplication by the common denominator reduces the loss estimate
    3/(n-3)+123/(n+12) ≤ 126/n to this linear comparison. -/
theorem loss_cancellation (n : Int) (order : 21 ≤ n) :
    9*(n+12) ≤ 1476*(n-3) := by omega

/-- Denominator-cleared ratio for alpha = 4/5, theta = t/u. -/
def ratioPair (n d t u : Nat) : Nat × Nat :=
  let v := u*d*(n-3)
  let w := n-3-2*d
  let z := t*4*(n-1)
  (4*(w-d-1)*v-5*w*z, 5*w*(v-z))

theorem million_value :
    let (a,b) := ratioPair 1000000 450 101563 500000
    0 < b ∧ a*566642085507490289 = b*452903676723740289 := by decide

#print axioms envelope
#print axioms loss_cancellation
#print axioms million_value

end MeanPatching
