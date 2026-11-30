import Std

namespace MeanTour

/-- After clearing denominators the two candidate bounds have the form
    a*M ≤ B and m ≤ b*B (using separate scales on M and m). The identity
    x + y*b = k encodes the chosen ratio, and k*B ≤ l*A encodes repair. -/
theorem signed_mix (M m B A x y a b k l : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ordinary : a*M ≤ B) (mean : m ≤ b*B)
    (balance : x+y*b=k) (repair : k*B ≤ l*A) :
    (x*a)*M+y*m ≤ l*A := by
  have maxContribution := Int.mul_le_mul_of_nonneg_left ordinary hx
  have minContribution := Int.mul_le_mul_of_nonneg_left mean hy
  have total := congrArg (fun z : Int => z * B) balance
  simp only [Int.add_mul, Int.mul_assoc] at *
  omega

end MeanTour

#print axioms MeanTour.signed_mix
