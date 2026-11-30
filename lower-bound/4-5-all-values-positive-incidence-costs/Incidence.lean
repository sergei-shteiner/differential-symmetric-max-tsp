import Std

namespace PositiveIncidence

/-- One nonnegative charge and its excess over a threshold.
    A degree at most two can pay the excess at most twice. -/
theorem vertex_charge (d q a e : Int) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (he : 0 ≤ e) (hq : q ≤ a + e) : d*q ≤ d*a + 2*e := by
  have h := Int.mul_le_mul_of_nonneg_left hq hd
  have h' := Int.mul_le_mul_of_nonneg_right hd' he
  rw [Int.mul_add] at h
  omega

structure Slot where
  degree : Int
  price : Int
  excess : Int

/-- Summation proves the linear threshold formula for the costs incident
    with an arbitrary set of at most k tour edges. -/
theorem charge_sum (xs : List Slot) (a : Int)
    (valid : ∀ x ∈ xs, 0 ≤ x.degree ∧ x.degree ≤ 2 ∧
      0 ≤ x.excess ∧ x.price ≤ a + x.excess) :
    (xs.map (fun x => x.degree*x.price)).sum ≤
      (xs.map Slot.degree).sum*a + 2*(xs.map Slot.excess).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h0,h1,h2,h3⟩ := valid x (by simp)
    have hv := vertex_charge x.degree x.price a x.excess h0 h1 h2 h3
    have ht := ih (fun y hy => valid y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_mul, Int.mul_add]
    omega

theorem top_budget (degree cost a excess k : Int)
    (ha : 0 ≤ a) (count : degree ≤ 2*k) (charge : cost ≤ degree*a+2*excess) :
    cost ≤ 2*(k*a+excess) := by
  have bound := Int.mul_le_mul_of_nonneg_right count ha
  rw [Int.mul_assoc] at bound
  rw [Int.mul_add]
  omega

/-- Apply after multiplying every rational price by a common denominator.
    P and cB are the actual and incidence prices of the protected edges. -/
theorem dense_endpoint (A M H m P C cB U L B K : Int)
    (clip : M ≤ H) (pay : m ≤ P) (boundB : cB ≤ B)
    (opt : H-P ≤ C-cB+U) (retained : P+C-cB-K-L ≤ A)
    (budget : 5*L+4*U+5*K+B ≤ C) : 4*M+m ≤ 5*A := by omega

theorem sparse_endpoint (A M H m P : Int)
    (clip : M ≤ H) (pay : m ≤ P)
    (ordinary : 4*H+P ≤ 5*A) : 4*M+m ≤ 5*A := by omega

theorem dirac_threshold (R d deg : Int)
    (paths : 4*d+2 ≤ R) (neighbours : R-1-2*d ≤ deg) : R ≤ 2*deg := by omega

theorem insert_budget (j p removed : Int) (h : removed ≤ 2*(j-p)+2*p) : removed ≤ 2*j := by omega

theorem family_budget (g : Int) (hg : 4 ≤ g) :
    9*(256*(g*g)) + 1100*(8*(g*g)+2) + 19200*g + 220*512 ≤
      200*(256*(g*g)) := by
  have positive : 0 ≤ g-4 := by omega
  have quad := Int.mul_nonneg positive positive
  simp only [Int.sub_mul, Int.mul_sub] at quad
  omega

end PositiveIncidence

#print axioms PositiveIncidence.vertex_charge
#print axioms PositiveIncidence.charge_sum
#print axioms PositiveIncidence.top_budget
#print axioms PositiveIncidence.dense_endpoint
#print axioms PositiveIncidence.sparse_endpoint
#print axioms PositiveIncidence.dirac_threshold
#print axioms PositiveIncidence.insert_budget
#print axioms PositiveIncidence.family_budget
