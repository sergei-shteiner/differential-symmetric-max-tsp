import Std

namespace CappedLayerVariance

/-- There are b+1 equally likely layer labels. For each free vertex of
    integer mass w, choosing label 0 adds b*w to the centered sum and
    each of the other b labels subtracts w. The argument c records a
    fixed offset. The result is a sum over all actual label assignments. -/
def layerSum (b : Nat) (weights : List Int) (c : Int) (score : Int → Int) : Int :=
  match weights with
  | [] => score c
  | w :: rest =>
    ((List.range (b+1)).map fun label =>
      if label = 0 then layerSum b rest (c + (b : Int)*w) score
      else layerSum b rest (c-w) score).sum

private theorem sum_append (a b : List Int) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Int.add_assoc]

private theorem pow_nonnegative (x : Int) (n : Nat) (hx : 0 ≤ x) : 0 ≤ x^n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

private theorem layer_count (b : Nat) (u v : Int) :
    ((List.range (b+1)).map (fun x => if x = 0 then u else v)).sum = u + (b : Int)*v := by
  induction b with
  | zero => simp [List.range_succ, List.range_zero]
  | succ b ih =>
    rw [List.range_succ, List.map_append, sum_append, ih]
    simp [Int.add_mul, Int.add_assoc]

private theorem layer_step (b : Nat) (w : Int) (ws : List Int) (c : Int) (f : Int → Int) :
    layerSum b (w::ws) c f =
      layerSum b ws (c+(b : Int)*w) f + (b : Int)*layerSum b ws (c-w) f := by
  exact layer_count b (layerSum b ws (c+(b : Int)*w) f) (layerSum b ws (c-w) f)

/-- The expected centered sum is c, including under fixed assignments to
    vertices outside the free list. -/
theorem first_moment (b : Nat) (ws : List Int) (c : Int) :
    layerSum b ws c id = ((b : Int)+1)^ws.length * c := by
  induction ws generalizing c with
  | nil => simp [layerSum, Int.pow_zero]
  | cons w ws ih =>
    rw [layer_step, ih, ih, List.length_cons, Int.pow_succ]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one, Int.one_mul,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

def squares (ws : List Int) : Int := (ws.map fun w => w*w).sum

/-- The full second moment under independent uniform labels, with
    deterministic offset c. Cross terms vanish exactly. -/
theorem second_moment (b : Nat) (ws : List Int) (c : Int) :
    layerSum b ws c (fun x => x*x) =
      ((b : Int)+1)^ws.length * (c*c+(b : Int)*squares ws) := by
  induction ws generalizing c with
  | nil => simp [layerSum, squares, Int.pow_zero]
  | cons w ws ih =>
    rw [layer_step, ih, ih, List.length_cons, Int.pow_succ]
    have hs : squares (w::ws) = w*w+squares ws := by simp [squares]
    rw [hs]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add,
      Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

private theorem square_cap (ws : List Int) (d den : Int)
    (bounds : ∀ w ∈ ws, 0 ≤ w ∧ d*w ≤ den) :
    d*squares ws ≤ den*ws.sum := by
  induction ws with
  | nil => simp [squares]
  | cons w ws ih =>
    have head := bounds w (by simp)
    have h := Int.mul_le_mul_of_nonneg_right head.2 head.1
    have tail := ih (fun x hx => bounds x (by simp [hx]))
    have hs : squares (w::ws) = w*w+squares ws := by simp [squares]
    rw [hs, List.sum_cons, Int.mul_add, Int.mul_add, ← Int.mul_assoc]
    omega

/-- Divide by the number of assignments and by den². This gives
    Var(L*r_i | fixed source and target layers) ≤ (L-1)/d ≤ L/d:
    the remaining row entries are w/den, L=b+1, and every entry is ≤1/d.
    A fixed target makes no contribution to the centered variance. -/
theorem capped_variance (b : Nat) (ws : List Int) (d den : Int)
    (den_nonneg : 0 ≤ den) (row : ws.sum ≤ den)
    (bounds : ∀ w ∈ ws, 0 ≤ w ∧ d*w ≤ den) :
    d*layerSum b ws 0 (fun x => x*x) ≤
      ((b : Int)+1)^ws.length * (b : Int) * den * den := by
  have cap := square_cap ws d den bounds
  have rows := Int.mul_le_mul_of_nonneg_left row den_nonneg
  have h : d*squares ws ≤ den*den := by omega
  have mass : 0 ≤ ((b : Int)+1)^ws.length := pow_nonnegative _ _ (by omega)
  have scalar : 0 ≤ ((b : Int)+1)^ws.length * (b : Int) := Int.mul_nonneg mass (by omega)
  have bound := Int.mul_le_mul_of_nonneg_left h scalar
  rw [second_moment]
  simpa only [Int.zero_mul, Int.zero_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    using bound

private theorem scaled_majorant (b : Nat) (ws : List Int) (c K A : Int)
    (f g : Int → Int) (pointwise : ∀ x, K*f x ≤ g x + A) :
    K*layerSum b ws c f ≤ layerSum b ws c g + ((b : Int)+1)^ws.length*A := by
  induction ws generalizing c with
  | nil => simpa [layerSum, Int.pow_zero] using pointwise c
  | cons w ws ih =>
    rw [layer_step, layer_step, List.length_cons, Int.pow_succ]
    have s := ih (c+(b : Int)*w)
    have t := Int.mul_le_mul_of_nonneg_left (ih (c-w)) (by omega : 0 ≤ (b : Int))
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at s t ⊢
    omega

private theorem score_shift (b : Nat) (ws : List Int) (c t : Int) (f : Int → Int) :
    layerSum b ws c (fun x => f (x+t)) = layerSum b ws (c+t) f := by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih =>
    rw [layer_step, layer_step, ih, ih]
    rw [show c+(b : Int)*w+t = c+t+(b : Int)*w by omega,
        show c-w+t = c+t-w by omega]

private theorem square_nonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem positive_square (x t : Int) : (4*t)*max x 0 ≤ (x+t)*(x+t) := by
  by_cases h : 0 ≤ x
  · rw [show max x 0 = x by omega]
    have sq := square_nonnegative (x-t)
    rw [show 4*t = t+t+t+t by omega]
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm] at sq ⊢
    omega
  · rw [show max x 0 = 0 by omega, Int.mul_zero]
    exact square_nonnegative _

/-- A square-majorant form of the finite one-sided second-moment inequality.
    It avoids taking irrational square roots: t is any positive upper bound
    on the standard deviation, after a common rational rescaling. With
    nonnegative bias c, the mean of the positive part is at most c+t/2. -/
theorem positive_part (b : Nat) (ws : List Int) (c t : Int) (hc : 0 ≤ c) (ht : 0 < t)
    (variance : (b : Int)*squares ws ≤ t*t) :
    2*layerSum b ws c (fun x => max x 0) ≤ ((b : Int)+1)^ws.length * (2*c+t) := by
  have pointwise (x : Int) : (4*t)*max x 0 ≤ (x+(t-c))*(x+(t-c))+(4*t)*c := by
    have bias : max x 0 ≤ max (x-c) 0 + c := by omega
    have a := Int.mul_le_mul_of_nonneg_left bias (by omega : 0 ≤ 4*t)
    have d := positive_square (x-c) t
    rw [show x-c+t = x+(t-c) by omega] at d
    rw [Int.mul_add] at a
    omega
  have maj := scaled_majorant b ws c (4*t) ((4*t)*c) _ _ pointwise
  have shift := score_shift b ws c (t-c) (fun x => x*x)
  rw [show c+(t-c) = t by omega, second_moment] at shift
  change layerSum b ws c (fun x => (x+(t-c))*(x+(t-c))) = _ at shift
  rw [shift] at maj
  have mass := pow_nonnegative ((b : Int)+1) ws.length (by omega)
  have var := Int.mul_le_mul_of_nonneg_left variance mass
  have two (x : Int) : 2*x=x+x := by omega
  have four (x : Int) : 4*x=x+x+x+x := by omega
  apply Int.le_of_mul_le_mul_left (a := 2*t) (h := by omega)
  simp only [two, four, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm] at maj var ⊢
  omega

/-- The row cap implies the variance hypothesis of positive_part whenever
    b*den² ≤ d*t², with no probability hypotheses. -/
theorem capped_positive_part (b : Nat) (ws : List Int) (c t d den : Int)
    (hc : 0 ≤ c) (ht : 0 < t) (hd : 0 < d) (hden : 0 ≤ den) (row : ws.sum ≤ den)
    (bounds : ∀ w ∈ ws, 0 ≤ w ∧ d*w ≤ den) (scale : (b : Int)*den*den ≤ d*(t*t)) :
    2*layerSum b ws c (fun x => max x 0) ≤ ((b : Int)+1)^ws.length * (2*c+t) := by
  apply positive_part b ws c t hc ht
  apply Int.le_of_mul_le_mul_left (a := d) (h := hd)
  have sq := square_cap ws d den bounds
  have rows := Int.mul_le_mul_of_nonneg_left row hden
  have comb : d*squares ws ≤ den*den := by omega
  have val := Int.mul_le_mul_of_nonneg_left comb (by omega : 0 ≤ (b : Int))
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at scale val ⊢
  omega

end CappedLayerVariance

#print axioms CappedLayerVariance.first_moment
#print axioms CappedLayerVariance.second_moment
#print axioms CappedLayerVariance.capped_variance

#print axioms CappedLayerVariance.positive_part
#print axioms CappedLayerVariance.capped_positive_part
