import WheelRows64
import WheelProofFlip

/-! Every ordinary checker disagreement contributes one copy of γ to the
weighted cyclic transfer trace. -/
namespace WheelMarkedTrace
open Finset WheelRows64 WheelProofMatching WheelProofCuts WheelProofCircle WheelProofFlip
open scoped BigOperators

theorem weighted_colours {m n : ℕ} (e : Fin (m+1) ≃ Slots n)
    (marks : Finset (Fin (m+1))) (t z γ : ℚ≥0) (k : ℕ) :
    (∑ s : Finset (Slots n), t ^ bestExp (cycleArcs e marks) 4 k s *
      γ^(ordinary (cycleArcs e marks) s).card * z^s.card) =
    ∑ b : Bool, matProduct (fun i => entry64 t z γ k (decide (i ∈ marks))) b b := by
  rw [← circle_sum]
  refine Fintype.sum_equiv (labelling e) _ _ (fun s => ?_)
  have correction :
      (∏ i : Fin (m+1), (if !decide (i ∈ marks) &&
        decide (labelling e s (prev i) ≠ labelling e s i) then γ else 1)) =
        γ ^ (ordinary (cycleArcs e marks) s).card := by
    simp [ordinary,cycleArcs,labelling,← Finset.prod_filter]
  simp only [entry64,entry,prod_mul_distrib,prod_pow_eq_pow_sum,label_card,correction]
  rw [mul_right_comm]
  rfl

theorem layer_trace {m n j : ℕ} (e : Fin (m+1) ≃ Slots n)
    (marks : Finset (Fin (m+1))) (t z γ : ℚ≥0) (k : ℕ) :
    z^j * (∑ s : Layer (Slots n) j, t ^ bestExp (cycleArcs e marks) 4 k s.1 *
        γ^(ordinary (cycleArcs e marks) s.1).card) ≤
      ∑ b : Bool, matProduct (fun i => entry64 t z γ k (decide (i ∈ marks))) b b := by
  let f (s : Finset (Slots n)) :=
    t^bestExp (cycleArcs e marks) 4 k s * γ^(ordinary (cycleArcs e marks) s).card * z^s.card
  rw [← weighted_colours]
  calc
    _ = ∑ s : Layer (Slots n) j, f s.1 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      simp only [f, (mem_powersetCard.mp s.2).2, mul_comm]
    _ ≤ _ := by
      rw [sum_coe_sort ((univ : Finset (Slots n)).powersetCard j) f]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le _)

/-- Completion of the high-moment inequality once the local correlation
has been summed over matchings for each checker set. -/
theorem high_circle_of_sum {m n j q k : ℕ} (e : Fin (m+1) ≃ Slots n)
    (marks : Finset (Fin (m+1))) (t y z γ : ℚ≥0) (bad population : ℕ)
    (moment : ((2*n).choose j:ℚ≥0)*y^j*t^((4+k)*q)*bad ≤
      population*(1+2*t^4*y+y^2)^n *
      ∑ s : Layer (Slots n) j, t ^ bestExp (cycleArcs e marks) 4 k s.1 *
        γ^(ordinary (cycleArcs e marks) s.1).card) :
    z^j * (((2*n).choose j:ℚ≥0)*y^j*t^((4+k)*q)*bad) ≤
      population*(1+2*t^4*y+y^2)^n *
      ∑ b : Bool, matProduct (fun i => entry64 t z γ k (decide (i ∈ marks))) b b := by
  have h := mul_le_mul_left' moment (z^j)
  rw [mul_left_comm (z^j) (population*(1+2*t^4*y+y^2)^n)] at h
  exact h.trans (mul_le_mul_left' (layer_trace e marks t z γ k) _)

end WheelMarkedTrace
