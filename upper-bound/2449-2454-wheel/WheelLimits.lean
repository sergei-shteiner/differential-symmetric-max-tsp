import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limiting estimates used in the wheel proof. The assumption connecting
the bad-cut probability to these explicit majorants is a combinatorial
statement, separate from these analytic lemmas. -/
namespace WheelLimits
open Filter Topology

noncomputable def raw (m s : ℕ) : ℝ :=
  s * ((601/100 : ℝ) * ((s : ℝ) / m) ^ (3/10 : ℝ)) ^ s

noncomputable def small (m s : ℕ) : ℝ :=
  if 10000*s ≤ m then raw m s else 0

private theorem power_bound {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/10000) :
    (601/100 : ℝ) * x ^ (3/10 : ℝ) ≤ 2/5 := by
  have hten : (x ^ (3/10 : ℝ)) ^ (10 : ℕ) = x^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
    exact Real.rpow_natCast x 3
  have hcube := pow_le_pow_left₀ hx ht 3
  have bound : ((601/100 : ℝ) * x ^ (3/10 : ℝ)) ^ (10 : ℕ) ≤ (2/5 : ℝ)^10 := by
    rw [mul_pow, hten]
    norm_num at hcube ⊢
    linarith
  exact le_of_not_gt (fun h => (not_lt_of_ge bound)
    (pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 2/5) (by decide)))

theorem small_dominated (m s : ℕ) :
    ‖small m s‖ ≤ (s:ℝ) * (2/5 : ℝ)^s := by
  by_cases h : 10000*s ≤ m
  · simp only [small, if_pos h, raw, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    apply power_bound (by positivity)
    by_cases hm : m=0
    · simp [hm]
    · have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      apply (div_le_iff₀ hm').mpr
      have hh : 10000*(s:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
      linarith
  · simp only [small, if_neg h, norm_zero]
    positivity

theorem small_pointwise (s : ℕ) : Tendsto (fun m => small m s) atTop (𝓝 0) := by
  have eq : (fun m => small m s) =ᶠ[atTop] fun m => raw m s :=
    (eventually_ge_atTop (10000*s)).mono (fun m hm => if_pos hm)
  apply Tendsto.congr' eq.symm
  cases s with
  | zero => simp [raw]
  | succ s =>
    have hr := ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/10)).tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((s+1:ℕ):ℝ))
    have hz : (0:ℝ) ^ (3/10:ℝ) = 0 := Real.zero_rpow (by norm_num)
    have h := ((hr.const_mul (601/100:ℝ)).pow (s+1)).const_mul (((s+1:ℕ):ℝ))
    simpa [raw, hz, Function.comp_def] using h

theorem small_total : Tendsto (fun m => ∑' s, small m s) atTop (𝓝 0) := by
  have hsum : Summable (fun s : ℕ => (s:ℝ)*(2/5:ℝ)^s) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num [Real.norm_eq_abs] : ‖(2/5:ℝ)‖ < 1)
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0:ℝ))
    hsum small_pointwise (Eventually.of_forall small_dominated)

/-- m layers; each layer has a polynomial prefactor times an exponential.
This works with any uniform interval margin, however small. -/
theorem large_total {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Tendsto (fun m : ℕ => 2*(m:ℝ)*((m:ℝ)+1)*r^m) atTop (𝓝 0) := by
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hlt
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hlt
  convert (h₂.add h₁).const_mul 2 using 1
  · ext m
    ring
  · simp

theorem eventually_below {r K : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, (∑' s, small m s) + 2*(m:ℝ)*((m:ℝ)+1)*r^m < K := by
  have h := small_total.add (large_total hr hlt)
  exact (tendsto_order.mp h).2 K (by simpa using hK)

end WheelLimits
