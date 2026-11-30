import WheelCount64
import LayerExponent64

/-! Rates for the actual finite cardinal bounds of the 32/5 matching wheel. -/
namespace WheelLayer64
noncomputable section
open WheelCount64 WheelProofMatching
open CertifiedEntropy (fraction)
open CertifiedEntropy.W64
open LayerExponent (rate)
open Wheel64 (Row)

private theorem nnratio (v d : ℕ) : (NNRat.divNat v d : ℚ) = fraction (v,d) := by
  simp [fraction,NNRat.coe_divNat,Rat.divInt_eq_div]

theorem finite (r : Row) (hr : r ∈ Wheel64.rows) (a j q bad population : ℕ)
    (sj : j+q=checks a) (hj : 0 < j) (hq : 0 < q) (hP : 0 < population)
    (h : normal r a j bad population) :
    (bad:ℝ) ≤ 2*population*((j+q:ℝ)+1)*Real.exp ((j+q:ℝ)*F r (rate j (j+q))) := by
  apply LayerExponent64.from_count r hr (a+1) j q sj (by omega) hj hq
  · exact_mod_cast hP
  · unfold normal at h
    change (_:ℚ) ≤ _ at h
    rw [← sj] at h
    push_cast at h
    simp only [WheelRows64.z,WheelRows64.y,WheelRows64.t,WheelRows64.tilt,
      WheelRows64.eigen,nnratio] at h
    have real := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at real
    simpa [LayerExponent64.Z, LayerExponent64.Y, LayerExponent64.T,LayerExponent64.V,
      LayerExponent64.E,LayerExponent64.M,pairs,halfContacts,threshold,mgf,u,t,v,y,z,L,fraction,
      pow_two, pow_succ, mul_assoc] using real

/-- A single geometric majorant works for either crossing regime. Each
selected row comes with the real probability estimate for *any* exact
cardinal bound satisfying that row's normalized moment inequality. -/
theorem uniform : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ high : Bool, ∀ (a j : ℕ),
    rate j (checks a) ∈ Set.Icc (1/10000:ℝ) (1/2) → ∃ r ∈ Wheel64.rows,
    applicable high r = true ∧ ∀ bad population : ℕ, 0 < population →
    normal r a j bad population → (bad:ℝ)/population ≤ 2*((checks a:ℝ)+1)*ρ^(checks a) := by
  obtain ⟨η,hη,cert⟩ := CertifiedEntropy.W64.uniform_real_exponent
  refine ⟨Real.exp (-η),Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη),?_⟩
  intro high a j range
  obtain ⟨r,hr,where_,_,decay⟩ := cert high _ range
  refine ⟨r,hr,where_,?_⟩
  intro bad population ppos normal_
  have pos : (0:ℝ) < checks a := by unfold checks; positivity
  have lo := (le_div_iff₀ pos).mp range.1
  have hi := (div_le_iff₀ pos).mp range.2
  have rj : (0:ℝ) < j := by linarith
  have less : (j:ℝ) < checks a := by linarith
  have hj : 0 < j := by exact_mod_cast rj
  have hjm : j < checks a := by exact_mod_cast less
  have sj : j+(checks a-j) = checks a := by omega
  have rsj : (j:ℝ)+(checks a-j:ℕ)=(checks a:ℝ) := by exact_mod_cast sj
  have bound := finite r hr a j _ bad population sj hj (by omega) ppos normal_
  rw [sj,rsj] at bound
  have expb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left decay pos.le)
  rw [Real.exp_nat_mul (-η) (checks a)] at expb
  apply (div_le_iff₀ (by exact_mod_cast ppos)).mpr
  apply bound.trans
  calc
    _ ≤ 2*population*((checks a:ℝ)+1)*(Real.exp (-η))^(checks a) :=
      mul_le_mul_of_nonneg_left expb (by positivity)
    _ = _ := by ring

/-- The low-event concentration bound for *every* actual graph labelling. -/
theorem low_large_layer : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ (a n j : ℕ)
    (e : Fin (wheel a).length ≃ Slots n),
    rate j (checks a) ∈ Set.Icc (1/10000:ℝ) (1/2) →
      ((B e j false).card:ℝ)/Fintype.card (Equiv.Perm (Slots n)) ≤
        2*((checks a:ℝ)+1)*ρ^(checks a) := by
  obtain ⟨ρ,pos,lt,each⟩ := uniform
  refine ⟨ρ,pos,lt,?_⟩
  intro a n j e range
  obtain ⟨r,hr,app,bound⟩ := each false a j range
  have reg : r.regime ≠ .high := by simpa [applicable] using app
  exact bound _ _ Fintype.card_pos (low r hr reg a n j e)

end
end WheelLayer64
