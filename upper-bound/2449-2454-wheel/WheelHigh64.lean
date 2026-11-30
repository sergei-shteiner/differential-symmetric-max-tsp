import WheelLayer64

/-! Interface between the high-crossing combinatorial inequality and the
actual probability bound for all large layers of the density-32/5 wheel. -/
namespace WheelHigh64
noncomputable section
open WheelCount64 WheelRows64 WheelProofMatching WheelProofCircle WheelProofPeriod
open Wheel64 (Row)
open LayerExponent (rate)
open CertifiedEntropy.W64 (applicable)
open scoped BigOperators

/-- The specific remaining finite matching count, before any spectral
or entropy bound. Only the high-mode rows need this inequality. -/
def HighMoment : Prop := ∀ (r : Row), r ∈ Wheel64.rows → r.regime = .high →
    ∀ (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n), 0 < j → j ≤ n →
    z r^j * (((2*n).choose j:ℚ≥0)*y r^j*t r^((4+r.k)*halfContacts a)*(B e j true).card) ≤
      (Fintype.card (Equiv.Perm (Slots n))*(1+2*(t r)^4*y r+y r^2)^n) *
      ∑ b : Bool, matProduct (fun i => entry64 (t r) (z r) (NNRat.divNat 961 1024) r.k
        (decide (i ∈ marks (wheel a)))) b b

theorem high (H : HighMoment) (r : Row) (hr : r ∈ Wheel64.rows) (reg : r.regime = .high)
    (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n) (hj : 0 < j) (hn : j ≤ n) :
    normal r a j (B e j true).card (Fintype.card (Equiv.Perm (Slots n))) := by
  obtain ⟨sz,np⟩ := slot_count e
  obtain ⟨_,_,_,_,alt⟩ := WheelRows64.parameters r hr
  have hv : tilt r = 1 := alt.resolve_left (by simp [reg])
  have trace := row_trace r hr (64*(a+1))
  have gammaEq : gamma r = NNRat.divNat 961 1024 := by simp [gamma,reg]
  rw [gammaEq] at trace
  have total := (H r hr reg a n j e hj hn).trans (mul_le_mul_left' trace _)
  rw [sz] at total
  apply cancel r hr
  simpa only [hv,one_pow,mul_one,np] using total

/-- No assumptions on the spectra, entropy, graph topology, or lower
crossing regime remain. The sole premise is the explicit finite
correlation inequality in `HighMoment`. -/
theorem large (H : HighMoment) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n) (hi : Bool),
    rate j (checks a) ∈ Set.Icc (1/10000:ℝ) (1/2) →
      ((B e j hi).card:ℝ)/Fintype.card (Equiv.Perm (Slots n)) ≤
        2*((checks a:ℝ)+1)*ρ^(checks a) := by
  obtain ⟨ρ,pos,lt,each⟩ := WheelLayer64.uniform
  refine ⟨ρ,pos,lt,?_⟩
  intro a n j e hi range
  obtain ⟨r,hr,app,bound⟩ := each hi a j range
  apply bound _ _ Fintype.card_pos
  cases hi
  · exact low r hr (by simpa [applicable] using app) a n j e
  · have el : r.regime ≠ .low := by simpa [applicable] using app
    cases reg : r.regime with
    | low => exact False.elim (el reg)
    | plain => exact plain r hr reg a n j e true
    | high =>
      have mpos : (0:ℝ) < checks a := by unfold checks; positivity
      have lo := (le_div_iff₀ mpos).mp range.1
      have hmass := (slot_count e).1
      have cmass : (checks a:ℝ)=2*n := by exact_mod_cast hmass.symm
      have hi := (div_le_iff₀ mpos).mp range.2
      apply high H r hr reg a n j e
      · exact_mod_cast (show (0:ℝ) < j by linarith)
      · exact_mod_cast (show (j:ℝ) ≤ n by linarith)

end
end WheelHigh64
