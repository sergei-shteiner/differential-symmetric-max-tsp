import RefinedThreshold
import CertifiedWheel64
import RealThreshold

/-! Unconditional refined amplifiers and the 2449/2454 decision reduction
on original regular XOR formulas, relative only to the published tour gadget
and size interface. -/
namespace RefinedAssembly
open Filter Finset WheelProofMatching WheelProofCuts WheelProofPeriod WheelProofCircle
open WheelProofExistence WheelCopies HybridRounding TourReduction

theorem simple_expanders : ∀ᶠ a : ℕ in atTop, Amplifier64.Good a :=
  CertifiedWheel64.eventually_simple_expander

theorem gap_reduction (p q : ℕ) (hq : 0<q) (pq : p≤q) (beyond : 2449*q<2454*p) (minimum : ℕ) :
    ∃ a : ℕ, minimum ≤ 320*(a+1) ∧ 360*q ≤ 320*(a+1) ∧
      let e := Amplifier64.labels a
      let marks' := marks (rep wheel64 (Amplifier64.periods a+1))
      let A := cycleArcs e marks'
      ∃ π : Equiv.Perm (Slots (Amplifier64.half a)),
        (∀ i ∉ marks', permute π (checkerEdge (m := (rep wheel64 (Amplifier64.periods a+1)).length-1) e (Amplifier64.positive _) i) ∉ slotPairs (Amplifier64.half a)) ∧
        ∃ hw : Expands (WheelHybrid.wheel A π),
        ∀ {E X : ℕ} (owner : slot E → Fin X)
          (reg : ∀ x, Fintype.card {s : slot E // owner s=x}=A.marks.card) (rhs : Fin E → Bool)
          (noise : ℕ) (large : 40*q≤E) (fraction : 80*(q*noise)≤E),
          let h := hybrid A π hw owner reg rhs
          ∀ g : Graph, Gadget h g →
            g.size=8*((WheelHybrid.wheel A π).edges.length*X)+27*E+3*X+1 →
            ∀ out : Tour g, Quality g p q out →
            let errors := fun v => count (unsat v) ((each E).map (clauseOf owner rhs))
            ((∃ v, errors v≤noise) → decideFrom h g noise out=true) ∧
            ((∀ v, E≤2*errors v+2*noise) → decideFrom h g noise out=false) :=
  RefinedThreshold.from_amplifiers simple_expanders p q hq pq beyond minimum

/-- One rational threshold works on every graph for each real ratio strictly
above the ceiling. Apply gap_reduction with its numerator and denominator. -/
theorem real_guarantee {α : ℝ} (above : (2449:ℝ)/2454 < α) (unit : α≤1) :
    ∃ p q : ℕ, 0<q ∧ p≤q ∧ 2449*q<2454*p ∧ ∀ (g : TourReduction.Graph) (out : TourReduction.Tour g),
      RealThreshold.quality g α out → TourReduction.Quality g p q out :=
  RealThreshold.rational (by decide : 0<2454) above unit
end RefinedAssembly
