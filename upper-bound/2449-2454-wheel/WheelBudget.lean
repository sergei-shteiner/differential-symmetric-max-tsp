import WheelLimits
import WheelProofExistence
import WheelHybrid

/-! Turn quantitative estimates for individual cut sizes into an actual simple
wheel, with the exact incidence expansion needed by the XOR reduction. -/
namespace WheelBudget
open Filter Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofExistence WheelLimits

private theorem choose_even (n : ℕ) : (2*n).choose 2 = n*(2*n-1) := by
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem budget_of_fraction {n d P B : ℕ} (hn : 0<n) (hd : d ≤ 2*n)
    (density : 2*n-1 ≤ 10*(d-1)) (h : 10*B<P) :
    (2*n).choose 2 * B + (2*n-d)*(P*n) < (2*n).choose 2*P := by
  have hd' : 0<d := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*n-1 by omega)
  have h₂ := Nat.mul_le_mul_right P density
  have h₃ : 10*((2*n-1)*B) < 10*((d-1)*P) := by
    calc
      _ = (2*n-1)*(10*B) := by ring
      _ < (2*n-1)*P := h₁
      _ ≤ _ := by simpa [Nat.mul_assoc] using h₂
  have l := Nat.lt_of_mul_lt_mul_left h₃
  have eq : (d-1)+(2*n-d) = 2*n-1 := by omega
  have lt' : (2*n-1)*B+(2*n-d)*P < (2*n-1)*P := by
    calc
      _ < (d-1)*P+(2*n-d)*P := Nat.add_lt_add_right l _
      _ = _ := by rw [← Nat.add_mul, eq]
  rw [choose_even]
  nlinarith only [Nat.mul_lt_mul_of_pos_left lt' hn]

private theorem small_sum (m : ℕ) : Summable (small m) := by
  apply Summable.of_norm_bounded (g := fun s : ℕ => (s:ℝ)*(2/5:ℝ)^s)
  · simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num [Real.norm_eq_abs] : ‖(2/5:ℝ)‖ < 1)
  · exact small_dominated m

theorem small_nonneg (m s : ℕ) : 0 ≤ small m s := by
  unfold small raw
  split <;> positivity

/-- A pair of disjoint matching regimes may each cost the standard
2(m+1) exponential prefactor. The same bound includes a single-regime proof. -/
theorem fraction_sum {r : ℝ} (hr : 0 ≤ r) (_hlt : r < 1) {m : ℕ}
    (limit : (∑' s, small m s) + 2*(m:ℝ)*((m:ℝ)+1)*r^m < 1/80)
    (n P : ℕ) (B : ℕ → ℕ)
    (estimates : ∀ j ≤ n, (B j:ℝ)/P ≤ 8*small m j + 4*((m:ℝ)+1)*r^m)
    (hP : 0<(P:ℝ)) (hn : 0<n) (pairs : m=2*n) :
    10*(∑ j ∈ range (n+1), B j)<P := by
  have hn' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
  have htot := Finset.sum_le_sum (s := range (n+1)) (fun j hj =>
    estimates j (by have := mem_range.mp hj; omega))
  change (∑ j ∈ range (n+1), (B j:ℝ)/P) ≤ _ at htot
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at htot
  have major := sum_le_tsum (range (n+1)) (fun j _ => small_nonneg m j) (small_sum m)
  have hg := mul_le_mul_of_nonneg_right hn' (show 0 ≤ 4*((m:ℝ)+1)*r^m by positivity)
  have t0 : 0 ≤ ∑' j, small m j := tsum_nonneg (small_nonneg m)
  have hg0 : 0 ≤ (m:ℝ)*((m:ℝ)+1)*r^m := by positivity
  have lt : (∑ j ∈ range (n+1), (B j:ℝ))/P < 1/10 := by linarith
  have := (div_lt_iff₀ hP).mp lt
  exact_mod_cast (show 10*(∑ j ∈ range (n+1), (B j:ℝ)) < P by linarith)
 
theorem eventually_wheel {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ (k n : ℕ) (sz : k+1=m) (pairs : m=2*n)
      (e : Fin (k+1) ≃ Slots n) (hk : 0<k) (marks : Finset (Fin (k+1))),
      m-1 ≤ 10*(marks.card-1) →
      (∀ j ≤ n,
        ((failingPerms (j := j) (cycleArcs e marks)).card : ℝ) /
          Fintype.card (Equiv.Perm (Slots n)) ≤ 4*small m j + 4*((m:ℝ)+1)*r^m) →
      ∃ π : Equiv.Perm (Slots n),
        (∀ i ∉ marks, permute π (checkerEdge e hk i) ∉ slotPairs n) ∧
        HybridRounding.Expands (WheelHybrid.wheel (cycleArcs e marks) π) := by
  filter_upwards [eventually_below hr hlt (by norm_num : (0:ℝ)<1/80)] with m limit
  intro k n sz pairs e hk marks density estimates
  let P := Fintype.card (Equiv.Perm (Slots n))
  let B (j : ℕ) := (failingPerms (j := j) (cycleArcs e marks)).card
  have hP : 0<(P:ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0<n := by omega
  have ht := fraction_sum hr hlt limit n P B (fun j hj => (estimates j hj).trans (by linarith [small_nonneg m j])) hP hn pairs
  have hd : marks.card ≤ 2*n := by
    have := Finset.card_le_univ marks
    simpa [← pairs, ← sz] using this
  have budget := budget_of_fraction hn hd (by simpa [←pairs] using density) ht
  rw [← pairs, ← sz] at budget
  obtain ⟨π,avoid,expand⟩ := exists_wheel e hk marks (by simpa [P,B,←pairs,←sz] using budget)
  refine ⟨π,avoid,WheelHybrid.satisfies _ _ ?_⟩
  intro j s bad
  obtain ⟨c,hc,hbad⟩ := bad
  exact (not_lt_of_ge (expand j s c (mem_powerset.mp hc))) hbad

end WheelBudget
