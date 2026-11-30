import Std

namespace SeparatedThreePrices

/-- All lengths have been multiplied by a common denominator after subtracting
the two separate minima. The two candidate tours use the same binary ratio. -/
theorem four_fifths (u v result low high loss : Int)
    (leading : 5*u ≤ 6*result)
    (stitched : 5*(u+v) ≤ 6*(result+loss))
    (short : low ≤ loss) (long : high ≤ u+v)
    (paid : 174*loss ≤ 5*u) :
    4*high+low ≤ 5*result := by
  omega

/-- loss=16*q*r in the common scaling, where p is the large gap, q the
small gap, and r is the unscaled range of the leading binary objective. -/
theorem pay_loss (p q r : Int) (hr : 0 ≤ r) (spacing : 2784*q ≤ 5*p) :
    174*(16*q*r) ≤ 5*(p*r) := by
  have h := Int.mul_le_mul_of_nonneg_right spacing hr
  simp only [Int.mul_assoc] at h ⊢
  omega

/-- A form of the interpolation calculation for arbitrary binary ratios,
once its nonnegative mixing coefficients have been chosen. -/
theorem mix_candidates (a b k l U V A D : Int) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (first : a*U ≤ b*A) (both : a*(U+V) ≤ b*(A+D)) :
    (k+l)*(a*U) + l*(a*V) ≤ (k+l)*(b*A) + l*(b*D) := by
  have h := Int.mul_le_mul_of_nonneg_left first hk
  have g := Int.mul_le_mul_of_nonneg_left both hl
  simp only [Int.mul_add, Int.add_mul] at g ⊢
  omega

/-- Equal gaps, normalized edge prices 0,1,2. H counts twos, K counts
positive edges, and z is the number of ones. Every tour has score H+K. -/
theorem equal_gap_perturbation (A hi lo hMax kMax hMin kMin hTour kTour
    zMax zMin : Int)
    (first : 5*hMax + hMin ≤ 6*hTour)
    (second : 5*kMax + kMin ≤ 6*kTour)
    (score_h : 2*hTour+zMin ≤ A)
    (score_k : 2*kTour-zMax ≤ A)
    (long : hi ≤ hMax+kMax)
    (short : 2*lo ≤ 2*(hMin+kMin)+zMax-zMin) :
    10*hi+2*lo ≤ 12*A+7*(zMax-zMin) := by omega

theorem equal_gap_endpoint (A hi lo range : Int)
    (value : 10*hi+2*lo ≤ 12*A+7*range)
    (narrow : 35*range ≤ 2*(hi-lo)) : 4*hi+lo ≤ 5*A := by omega

end SeparatedThreePrices

#print axioms SeparatedThreePrices.four_fifths
#print axioms SeparatedThreePrices.pay_loss
#print axioms SeparatedThreePrices.mix_candidates

#print axioms SeparatedThreePrices.equal_gap_perturbation
#print axioms SeparatedThreePrices.equal_gap_endpoint
