import TourReduction
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A real differential guarantee strictly above a rational threshold gives
a single rational guarantee in the separating interval, uniformly for all
graphs and tours. There is no quotient by the range of tour weights. -/
namespace RealThreshold
open TourReduction

def quality (g : Graph) (α : ℝ) (out : Tour g) : Prop :=
  ∃ lo hi : Tour g, (∀ t, score g lo ≤ score g t ∧ score g t ≤ score g hi) ∧
    α*((score g hi:ℝ)-score g lo) ≤ (score g out:ℝ)-score g lo

theorem rational {a b : ℕ} (hb : 0<b) {α : ℝ} (above : (a:ℝ)/b<α) (unit : α≤1) :
    ∃ p q : ℕ, 0<q ∧ p≤q ∧ a*q<b*p ∧
      ∀ (g : Graph) (out : Tour g), quality g α out → Quality g p q out := by
  obtain ⟨r,hr,ha⟩ := exists_rat_btwn above
  have den : 0<(r.den:ℝ) := by exact_mod_cast r.den_pos
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have rn : (0:ℝ)<r := lt_of_le_of_lt (by positivity : 0≤(a:ℝ)/b) hr
  have hp : 0≤r.num := (Rat.num_nonneg.mpr (Rat.cast_nonneg.mp rn.le))
  let p := r.num.toNat
  have pp : (p:ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg hp
  have repr : (r:ℝ) = (p:ℝ)/r.den := by rw [pp,Rat.cast_def]
  rw [repr] at hr ha
  have pq := (div_le_iff₀ den).mp (ha.le.trans unit)
  have ab := (div_lt_div_iff₀ bpos den).mp hr
  refine ⟨p,r.den,r.den_pos,by exact_mod_cast (show (p:ℝ)≤r.den by simpa using pq),
    by exact_mod_cast (show (a:ℝ)*r.den < b*p by simpa [mul_comm] using ab),?_⟩
  intro g out qual
  obtain ⟨lo,hi,extremes,hq⟩ := qual
  refine ⟨lo,hi,extremes,?_⟩
  have gap : (0:ℝ) ≤ (score g hi:ℝ)-score g lo := by
    exact sub_nonneg.mpr (by exact_mod_cast (extremes lo).2)
  have h := (mul_le_mul_of_nonneg_right ha.le gap).trans hq
  rw [div_mul_eq_mul_div, div_le_iff₀ den] at h
  exact_mod_cast (show (p:ℝ)*((score g hi:ℝ)-score g lo) ≤
      (r.den:ℝ)*((score g out:ℝ)-score g lo) by simpa [mul_comm] using h)
end RealThreshold
