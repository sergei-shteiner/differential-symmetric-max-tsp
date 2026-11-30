import Std

namespace ApproxPatching

/-- Integer-scaled tangent inequality for the reciprocal. The variables
    x and y can represent 4(R-1) and a common denominator divided by x. -/
theorem reciprocal_tangent (a x y K : Int) (hy : 0 ≤ y) (hk : x*y=K) :
    a*K + a*K ≤ K*x + (a*a)*y := by
  subst K
  have hs : 0 ≤ (x-a)*(x-a) := by
    by_cases h : 0 ≤ x-a
    · exact Int.mul_nonneg h h
    · have h' : x-a ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
  have hh := Int.mul_nonneg hs hy
  simp only [Int.sub_mul, Int.mul_sub] at hh
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hh ⊢
  omega

structure Atom where
  mass : Int
  x : Int
  y : Int

def total (f : Atom → Int) (atoms : List Atom) : Int :=
  (atoms.map f).sum

theorem integrated (a K : Int) (atoms : List Atom)
    (valid : ∀ z ∈ atoms, 0 ≤ z.mass ∧ 0 ≤ z.y ∧ z.x*z.y=K) :
    a*K * total (·.mass) atoms + a*K * total (·.mass) atoms ≤
      K * total (fun z => z.mass*z.x) atoms +
      (a*a) * total (fun z => z.mass*z.y) atoms := by
  induction atoms with
  | nil => simp [total]
  | cons z zs ih =>
    obtain ⟨hm, hy, hk⟩ := valid z (by simp)
    have tail := ih (fun u hu => valid u (by simp [hu]))
    have front := Int.mul_le_mul_of_nonneg_left (reciprocal_tangent a z.x z.y K hy hk) hm
    simp only [Int.mul_add] at front
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add]
    unfold total at tail
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at front tail ⊢
    omega

/-- Finite Jensen bound for an upper-bounded first moment.
    Atom masses may already include the tilt q_u q_v.
    Exact rational state probabilities are handled by a common scaling. -/
theorem tilted_reciprocal (a K : Int) (atoms : List Atom) (ha : 0<a) (hK : 0≤K)
    (valid : ∀ z ∈ atoms, 0 ≤ z.mass ∧ 0 ≤ z.y ∧ z.x*z.y=K)
    (mean : total (fun z => z.mass*z.x) atoms ≤ a * total (·.mass) atoms) :
    K * total (·.mass) atoms ≤ a * total (fun z => z.mass*z.y) atoms := by
  have h := integrated a K atoms valid
  have bound := Int.mul_le_mul_of_nonneg_left mean hK
  apply Int.le_of_mul_le_mul_left (a := a) (h := ha)
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h bound ⊢
  omega

end ApproxPatching
