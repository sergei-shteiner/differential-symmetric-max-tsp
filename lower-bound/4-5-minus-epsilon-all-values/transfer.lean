import Std

namespace CappedCostTransfer

/-- All ratios share denominator `q`, and all tour weights share a separate
    choice of units. Write `s/q` for the ordinary ratio, `r/q` for the
    differential target, `x/q` for repair loss, and `z/q` for the bound on
    the centered minimum. Scores may be signed. -/
theorem transfer (q s r x z H M m A : Int)
    (q_pos : 0 < q) (target_nonneg : 0 ≤ r) (target_le_one : r ≤ q)
    (H_nonneg : 0 ≤ H) (maximum_bound : M ≤ H)
    (minimum_bound : q * m ≤ z * H)
    (ordinary_after_repair : (s - x) * H ≤ q * A)
    (error_budget : q * x + (q - r) * z ≤ q * (s - r)) :
    r * M + (q - r) * m ≤ q * A := by
  have spare : 0 ≤ q - r := by omega
  have hM := Int.mul_le_mul_of_nonneg_left maximum_bound target_nonneg
  have hm := Int.mul_le_mul_of_nonneg_left minimum_bound spare
  have hb := Int.mul_le_mul_of_nonneg_right error_budget H_nonneg
  have upper := Int.mul_le_mul_of_nonneg_left ordinary_after_repair (by omega : 0 ≤ q)
  apply Int.le_of_mul_le_mul_left (a := q) (h := q_pos)
  have cap := Int.mul_le_mul_of_nonneg_left hM (by omega : 0 ≤ q)
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at cap hm hb upper ⊢
  omega

/-- Four fifths with denominator `5*k`. The budget is the denominator-cleared
    form of `ξ + (1−ρ)ζ ≤ 4/5 − ρ`. -/
theorem four_fifths_transfer (k r x z H M m A : Int)
    (k_pos : 0 < k) (target_nonneg : 0 ≤ r) (target_le_one : r ≤ 5*k)
    (H_nonneg : 0 ≤ H) (maximum_bound : M ≤ H)
    (minimum_bound : (5*k) * m ≤ z * H)
    (ordinary_after_repair : (4*k - x) * H ≤ (5*k) * A)
    (error_budget : (5*k)*x + (5*k-r)*z ≤ (5*k)*(4*k-r)) :
    r * M + (5*k-r) * m ≤ (5*k) * A :=
  transfer (5*k) (4*k) r x z H M m A (by omega) target_nonneg target_le_one
    H_nonneg maximum_bound minimum_bound ordinary_after_repair error_budget

/-- At the endpoint the scalar inequality requires zero losses, when both
    loss parameters are nonnegative. -/
theorem endpoint_budget (k x z : Int) (k_pos : 0 < k)
    (x_nonneg : 0 ≤ x) (z_nonneg : 0 ≤ z)
    (budget : (5*k)*x + (5*k-4*k)*z ≤ (5*k)*(4*k-4*k)) : x = 0 ∧ z = 0 := by
  have u := Int.le_of_mul_le_mul_left (a := k) (b := 5*x+z) (c := 0) (by
    simp only [Int.mul_add, Int.mul_zero]
    have he : 5*k-4*k = k := by omega
    rw [he, Int.sub_self, Int.mul_zero] at budget
    simpa only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using budget) k_pos
  omega

/-- Clipping commutes with summation after recording the total negative part.
    Taking `xs` to be a tour's edge list gives the exact difference in costs. -/
theorem clipping_identity {E : Type} (w : E → Int) (xs : List E) :
    (xs.map (fun e => max (w e) 0)).sum =
      (xs.map w).sum + (xs.map (fun e => max (-w e) 0)).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : 0 ≤ w e <;> omega

/-- The required endpoint slots consist of a layer-boundary slot `B` and
    missing matches `e`. The identity used here requires no independence. -/
theorem endpoint_pair (Bi Bj ei ej qi qj : Int)
    (split_i : qi = Bi + ei) (split_j : qj = Bj + ej)
    (boundary_i : Bi ≤ 1) (slots_j : qj ≤ 2)
    (missing_i : 0 ≤ ei) (missing_j : 0 ≤ ej) :
    qi*qj ≤ Bi*Bj + 2*ei + 2*ej := by
  have mi := Int.mul_le_mul_of_nonneg_right slots_j missing_i
  have mj := Int.mul_le_mul_of_nonneg_right boundary_i missing_j
  have h : qi*qj = Bi*Bj + Bi*ej + qj*ei := by
    rw [split_i, Int.add_mul, split_j, Int.mul_add, Int.mul_comm ei]
  omega

private theorem sum_bound {E : Type} (f g : E → Int) (xs : List E)
    (pointwise : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := pointwise a (by simp)
    have tail := ih (fun e he => pointwise e (by simp [he]))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_majorant {E : Type} (B u v : E → Int) (xs : List E) :
    (xs.map (fun x => B x + 2*u x + 2*v x)).sum =
      (xs.map B).sum + 2*(xs.map u).sum + 2*(xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]; omega

/-- Finite rational sample spaces are represented by a common denominator
    and repeated outcomes. Apply with `den = L²`. Independence of the two
    boundary-layer events supplies `boundary_moment`, and the one-vertex
    matching estimates give `missing_i` and `missing_j`. -/
theorem endpoint_moment {E : Type} (xs : List E) (Bi Bj ei ej qi qj : E → Int)
    (den : Int) (den_nonneg : 0 ≤ den)
    (slots : ∀ t ∈ xs, qi t = Bi t + ei t ∧ qj t = Bj t + ej t ∧
      Bi t ≤ 1 ∧ qj t ≤ 2 ∧ 0 ≤ ei t ∧ 0 ≤ ej t)
    (boundary_moment : den*(xs.map (fun t => Bi t * Bj t)).sum ≤ 4*xs.length)
    (missing_i : den*(xs.map ei).sum ≤ 2*xs.length)
    (missing_j : den*(xs.map ej).sum ≤ 2*xs.length) :
    den*(xs.map (fun t => qi t * qj t)).sum ≤ 12*xs.length := by
  have pw (t : E) (ht : t ∈ xs) := by
    obtain ⟨i,j,b,q,c,d⟩ := slots t ht
    exact endpoint_pair _ _ _ _ _ _ i j b q c d
  have h := sum_bound _ _ xs pw
  rw [sum_majorant] at h
  have h' := Int.mul_le_mul_of_nonneg_left h den_nonneg
  simp only [Int.mul_add, ← Int.mul_assoc] at h'
  have he (v : Int) : den*2*v = 2*(den*v) := by rw [Int.mul_comm den, Int.mul_assoc]
  rw [he, he] at h'
  omega

/-- For `u/q = 1/L`, the cutoff `7/L ≤ (s-r)/q` pays both losses.
    Applying `transfer` with `x=u` and `z=6*u` proves the claimed ratio. -/
theorem seven_over_L_budget (q s r u : Int) (q_nonneg : 0 ≤ q)
    (target_nonneg : 0 ≤ r) (u_nonneg : 0 ≤ u) (cutoff : 7*u ≤ s-r) :
    q*u + (q-r)*(6*u) ≤ q*(s-r) := by
  have budget := Int.mul_le_mul_of_nonneg_left cutoff q_nonneg
  have loss := Int.mul_nonneg target_nonneg u_nonneg
  have he (k v : Int) : k * (v*u) = v*(k*u) := by rw [← Int.mul_assoc, Int.mul_comm k v, Int.mul_assoc]
  rw [he] at budget
  rw [Int.sub_mul, he q 6, he r 6]
  omega

end CappedCostTransfer

#print axioms CappedCostTransfer.transfer
#print axioms CappedCostTransfer.four_fifths_transfer
#print axioms CappedCostTransfer.endpoint_budget
#print axioms CappedCostTransfer.clipping_identity
#print axioms CappedCostTransfer.endpoint_pair
#print axioms CappedCostTransfer.endpoint_moment
#print axioms CappedCostTransfer.seven_over_L_budget
