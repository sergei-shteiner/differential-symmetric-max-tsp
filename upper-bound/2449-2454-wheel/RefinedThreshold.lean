import Amplifier64
import WheelCopies
import TourReduction

/-! The 2449/2454 promised-gap reduction given the refined amplifiers on original, fixed-occurrence XOR
inputs. Beyond amplifier existence, only the tour gadget's published cost and size interface remains
an explicit premise at the TSP end. No amplifier or rounding premise. -/
namespace RefinedThreshold
open Finset WheelProofMatching WheelProofCuts WheelProofPeriod WheelProofCircle
open WheelProofExistence WheelCopies HybridRounding TourReduction Filter

/-- Every rational ratio strictly above 2449/2454 decides the promised source
gap. The wheel can be taken larger than ANY fixed source occurrence threshold.
The result is independent of how the source PCP produces the formula. -/
theorem from_amplifiers (amplifiers : ∀ᶠ a : ℕ in atTop, Amplifier64.Good a) (p q : ℕ) (hq : 0<q) (pq : p≤q) (beyond : 2449*q<2454*p) (minimum : ℕ) :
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
            ((∀ v, E≤2*errors v+2*noise) → decideFrom h g noise out=false) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp amplifiers
  let a := a₀+minimum+360*q
  have ha : a₀ ≤ a := by dsimp [a]; omega
  have largeD : 360*q≤320*(a+1) := by dsimp [a]; omega
  obtain ⟨π,avoid,hw⟩ := ha₀ a ha
  refine ⟨a,by dsimp [a]; omega,largeD,π,avoid,hw,?_⟩
  dsimp only
  intro E X owner reg rhs noise large fraction g gadget cities out quality
  let A := cycleArcs (Amplifier64.labels a) (marks (rep wheel64 (Amplifier64.periods a+1)))
  let h := hybrid A π hw owner reg rhs
  have occ := occurrence_count A owner reg
  have d : A.marks.card=320*(a+1) := by
    change (marks (rep wheel64 (Amplifier64.periods a+1))).card=320*(a+1)
    rw [(wheel_sizes _).2.2.2]; unfold Amplifier64.periods; omega
  have edges : (WheelHybrid.wheel A π).edges.length=2912*(a+1) := by
    rw [wheel_edges,d]
    simp only [Fintype.card_fin]
    change (rep wheel64 (Amplifier64.periods a+1)).length+320*(a+1)+Amplifier64.half a=2912*(a+1)
    rw [(wheel_sizes _).2.2.1]
    unfold Amplifier64.periods Amplifier64.half
    omega
  rw [d] at occ
  change g.size = 8*((WheelHybrid.wheel A π).edges.length*X)+27*E+3*X+1 at cities
  rw [edges] at cities
  have sz : 5*g.size=1227*E+5*(3*X+1) := by
    rw [cities]; nlinarith only [occ]
  have ne : h.clauses.length=E := by simp [h,hybrid,each]
  have nx : h.vars.length=X := by simp [h,hybrid,each]
  have den : (0:ℤ)<q := by exact_mod_cast hq
  have cmp : (p:ℤ)≤q := by exact_mod_cast pq
  have th : 2449*(q:ℤ)<2454*p := by exact_mod_cast beyond
  have verdict := distinguish h g gadget p q 1227 noise (320*(a+1)) out quality
    den (Int.ofNat_zero_le p) cmp ((both_specializations _ _).2 th)
    (by rw [ne,nx]; exact_mod_cast sz)
    (by rw [ne,nx]; exact_mod_cast occ)
    (by exact_mod_cast largeD) (by rw [ne]; exact_mod_cast large)
    (by rw [ne]; exact_mod_cast fraction)
  simpa only [ne,h,source_eq] using verdict
end RefinedThreshold
