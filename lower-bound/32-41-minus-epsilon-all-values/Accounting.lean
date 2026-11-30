import Std

namespace CappedTwoFactor

/-- All rewards and nonnegative errors are scaled by a common denominator.
    Both inequalities apply to the better returned repaired tour. -/
theorem blend (A M m e f : Int) (ordinary : 4*M ≤ 5*A+5*e)
    (patched : 12*M+9*m ≤ 16*A+16*f) :
    32*M+9*m ≤ 41*A+25*e+16*f := by omega

theorem restoreCharge (A M m c err : Int)
    (mixed : 32*M+9*m ≤ 41*A+err) :
    32*(M+c)+9*(m+c) ≤ 41*(A+c)+err := by omega

theorem strictGain : 7*41 < 9*32 := by decide

/-- Five-sixths thinning and two-thirds retention give eight-ninths free degree. -/
theorem endpointBalance (D q n : Int) (total : 3*D=5*n)
    (cut : 3*q=6*n-2*D) : 9*q=8*n := by omega

end CappedTwoFactor
