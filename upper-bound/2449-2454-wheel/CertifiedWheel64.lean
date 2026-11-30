import WheelProofHighFixed

/-! Expansion of the concrete density-32/5 family, with all finite
matching estimates, numerical certificates, and asymptotics discharged. -/
namespace CertifiedWheel64
open WheelProofMatching WheelCount64
open LayerExponent (rate)

/-- The same geometric majorant works for both restricted matching events
and every checker labelling in the macroscopic range. -/
theorem large_layers : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n) (hi : Bool),
    rate j (checks a) ∈ Set.Icc (1/10000:ℝ) (1/2) →
      ((B e j hi).card:ℝ)/Fintype.card (Equiv.Perm (Slots n)) ≤
        2*((checks a:ℝ)+1)*ρ^(checks a) :=
  WheelHigh64.large (WheelHighFromFixed.high_moment WheelProofHighFixed.all_fixed)

/-- A simple wheel with 320(a+1) contacts and 1728(a+1) checkers exists
for every sufficiently large a, and every cut has the required expansion. -/
theorem eventually_simple_expander : ∀ᶠ a : ℕ in Filter.atTop, Amplifier64.Good a :=
  WheelHighFromFixed.eventual_graphs WheelProofHighFixed.all_fixed

end CertifiedWheel64
