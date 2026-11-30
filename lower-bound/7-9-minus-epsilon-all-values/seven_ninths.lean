import Std

namespace SevenNinths

/-- All rational scores and absolute error bounds can be jointly scaled to
    integers. A is the better of the two polynomial-time candidates. -/
theorem portfolio (M m A err : Int)
    (ordinary : 4*M ≤ 5*A)
    (mixed : 3*M + 2*m ≤ 4*A + 4*err) :
    7*M + 2*m ≤ 9*A + 4*err := by omega

/-- Split the absolute slack into the PTAS/cover loss, the path-joining
    loss, and the finite error in replacing the mean by twice the minimum. -/
theorem mix_inputs (M m mu S T e₁ e₂ e₃ : Int)
    (cover : M ≤ S + e₁)
    (joining : 3*S + mu ≤ 4*T + e₂)
    (mean : 2*m ≤ mu + e₃) :
    3*M + 2*m ≤ 4*T + (3*e₁ + e₂ + e₃) := by omega

theorem concrete_77 (M m A err : Int)
    (ordinary : 4*M ≤ 5*A) (mixed : 3*M+2*m ≤ 4*A+4*err)
    (spread : 3*m ≤ 2*M) (small : 180*err ≤ M) :
    77*M + 23*m ≤ 100*A := by
  have h := portfolio M m A err ordinary mixed
  omega

theorem concrete_76 (M m A : Int) (spread : m ≤ M)
    (higher : 77*M + 23*m ≤ 100*A) :
    19*M + 6*m ≤ 25*A := by omega

end SevenNinths
