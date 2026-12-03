import DifferentialRatioProgram
import StrictDifferentialTarget
import OrdinaryRationalSerialization

/-! Ordinary-to-differential reductions for the ordinary 7/9 and 4/5
guarantees. Each reduction uses the supplied metered implementation. Its
ordinary approximation and polynomial cost on nonnegative integral queries
are explicit hypotheses. The original rational weights may have either sign. -/
namespace DifferentialEndpointReductions

open OrdinaryRationalExactWork (Input Represents payload)
open RationalInput (Instance score shortest longest)
open Differential751Program (Backend)
open DifferentialRatioProgram (OrdinaryBound)

/-- One execution returns the tour and its cost in the project's cost model.
The polynomial is uniform over sizes, edge weights and valid serializations. -/
def Guarantees (ρ : ℚ) (precision : Nat) (backend : Backend) : Prop :=
  ∃ A k : Nat, ∀ {n : Nat} (data : Input n) (w : Instance n),
    Represents data w → (∀ i j, w i j = w j i) →
    let t := Differential751Program.runAt precision backend data
    t.1.Perm (List.range n) ∧
    score w (shortest w).val + ρ * (score w (longest w).val - score w (shortest w).val)
      ≤ score w t.1 ∧
    t.2 ≤ A * (payload data + 1)^k

/-- The parameter and polynomial constants may depend on the fixed target
and on the ordinary implementation. -/
theorem transfer (p q : Nat) (ε : ℚ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (hε : 0 < ε) (backend : Backend) (P : Nat → Nat → Nat)
    (ordinary : OrdinaryBound p q backend P) (poly : Differential751Polynomial.Bounded P) :
    Guarantees ((p : ℚ) / q - ε) (StrictDifferentialTarget.parameter p q ε) backend := by
  obtain ⟨A, k, ok⟩ := DifferentialRatioProgram.full_bound
    (StrictDifferentialTarget.numerator p q ε) (StrictDifferentialTarget.denominator p q ε)
    p q (StrictDifferentialTarget.strict p q ε hp hq hε) hq hpq backend P ordinary poly
  refine ⟨A, k, ?_⟩
  intro n data w valid sym
  obtain ⟨tour, quality, cost⟩ := ok data w valid sym
  exact ⟨tour, StrictDifferentialTarget.weaken p q ε w _ quality, cost⟩

/-- Paluch–Mucha–Mądry give the ordinary 7/9 source specification. -/
theorem seven_ninths (ε : ℚ) (hε : 0 < ε) (backend : Backend) (P : Nat → Nat → Nat)
    (ordinary : OrdinaryBound 7 9 backend P) (poly : Differential751Polynomial.Bounded P) :
    Guarantees (7/9 - ε) (StrictDifferentialTarget.parameter 7 9 ε) backend :=
  transfer 7 9 ε (by decide) (by decide) (by decide) hε backend P ordinary poly

/-- The Dudycz–Marcinkowski–Paluch–Rybicki ordinary 4/5 ratio as the source
specification. The exchange construction is discussed in the audit. -/
theorem four_fifths (ε : ℚ) (hε : 0 < ε) (backend : Backend) (P : Nat → Nat → Nat)
    (ordinary : OrdinaryBound 4 5 backend P) (poly : Differential751Polynomial.Bounded P) :
    Guarantees (4/5 - ε) (StrictDifferentialTarget.parameter 4 5 ε) backend :=
  transfer 4 5 ε (by decide) (by decide) (by decide) hε backend P ordinary poly

/-- Every symmetric rational instance admits a valid serialization. -/
theorem every_instance {ρ : ℚ} {precision : Nat} {backend : Backend}
    (h : Guarantees ρ precision backend) :
    ∃ A k : Nat, ∀ {n : Nat} (w : Instance n), (∀ i j, w i j = w j i) →
      let data := OrdinaryRationalSerialization.encode w
      let t := Differential751Program.runAt precision backend data
      t.1.Perm (List.range n) ∧
      score w (shortest w).val + ρ * (score w (longest w).val - score w (shortest w).val)
        ≤ score w t.1 ∧
      t.2 ≤ A * (payload data + 1)^k := by
  obtain ⟨A, k, ok⟩ := h
  exact ⟨A, k, fun w sym => ok _ w (OrdinaryRationalSerialization.valid w) sym⟩

/-- A fixed real tolerance can be met by choosing a rational precision before
the backend or instance is supplied. The bound is on the same encoded run. -/
theorem real_tolerance (p q : Nat) (ε : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≤ q) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < δ ∧ (δ : ℝ) < ε ∧
      ∀ (backend : Backend) (P : Nat → Nat → Nat), OrdinaryBound p q backend P →
      Differential751Polynomial.Bounded P → ∃ A k : Nat,
      ∀ {n : Nat} (data : Input n) (w : Instance n), Represents data w →
      (∀ i j, w i j = w j i) →
      let t := Differential751Program.runAt (StrictDifferentialTarget.parameter p q δ) backend data
      t.1.Perm (List.range n) ∧
      (score w (shortest w).val : ℝ) + ((p : ℝ)/q - ε) *
        ((score w (longest w).val : ℝ) - (score w (shortest w).val : ℝ)) ≤ (score w t.1 : ℝ) ∧
      t.2 ≤ A * (payload data + 1)^k := by
  obtain ⟨δ, pos, smaller⟩ := exists_rat_btwn hε
  have pos' : (0 : ℚ) < δ := by exact_mod_cast pos
  refine ⟨δ, pos', smaller, ?_⟩
  intro backend P ordinary poly
  obtain ⟨A, k, ok⟩ := transfer p q δ hp hq hpq pos' backend P ordinary poly
  refine ⟨A, k, ?_⟩
  intro n data w valid sym
  obtain ⟨tour, quality, cost⟩ := ok data w valid sym
  refine ⟨tour, ?_, cost⟩
  have cast := (Rat.cast_le (K := ℝ)).mpr quality
  push_cast at cast
  have span : (score w (shortest w).val : ℝ) ≤ (score w (longest w).val : ℝ) := by
    exact_mod_cast (RationalInput.extrema w (longest w)).1
  exact (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_sub_left smaller.le ((p : ℝ)/q)) (sub_nonneg.mpr span)) _).trans cast

end DifferentialEndpointReductions
#print axioms DifferentialEndpointReductions.real_tolerance
#print axioms DifferentialEndpointReductions.seven_ninths
#print axioms DifferentialEndpointReductions.four_fifths
#print axioms DifferentialEndpointReductions.every_instance
