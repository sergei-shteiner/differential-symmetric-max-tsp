import RefinedAssembly
import PromiseNoise

/-! Decision theorem for every nonempty regular XOR source instance and
every real differential guarantee strictly above 2449/2454. The two existing
results used outside Lean are the hardness of this source promise and the
polynomial-time symmetric TSP gadget with its two tour/assignment bounds. -/
namespace MainTheorem
open WheelCopies HybridRounding TourReduction WheelProofCircle WheelProofMatching
open WheelProofPeriod WheelProofExistence

abbrev pattern (a : ℕ) := rep wheel64 (Amplifier64.periods a+1)
noncomputable abbrev arcs (a : ℕ) := cycleArcs (Amplifier64.labels a) (marks (pattern a))
abbrev noDuplicate (a : ℕ) (π : Equiv.Perm (Slots (Amplifier64.half a))) :=
  ∀ i ∉ marks (pattern a), permute π (checkerEdge (m := (pattern a).length-1)
    (Amplifier64.labels a) (Amplifier64.positive _) i) ∉ slotPairs (Amplifier64.half a)
noncomputable def sourceErrors {E X : ℕ} (owner : slot E → Fin X) (rhs : Fin E → Bool) (v : Fin X → Bool) :=
  count (unsat v) ((each E).map (clauseOf owner rhs))

/-- Fix α. Choose the rational PCP error 1/(160q). For ANY minimum allowed
source occurrence count there exists a single fixed wheel. The same integer
test on a returned tour then distinguishes YES from NO for all nonempty
regular inputs. No assumed graph existence, numerical budget, minimum
instance size, or integer-rounding premise remains. -/
theorem regular_source_decision {α : ℝ} (above : (2449:ℝ)/2454 < α) (unit : α≤1) :
    ∃ q : ℕ, 0<q ∧ ∀ minimum : ℕ,
    ∃ a : ℕ, minimum ≤ (arcs a).marks.card ∧
    ∃ π : Equiv.Perm (Slots (Amplifier64.half a)), noDuplicate a π ∧
    ∃ hw : Expands (WheelHybrid.wheel (arcs a) π),
    ∀ {E X : ℕ}, 0<E → ∀ (owner : slot E → Fin X)
      (reg : ∀ x, Fintype.card {s : slot E // owner s=x}=(arcs a).marks.card) (rhs : Fin E → Bool),
      let h := hybrid (arcs a) π hw owner reg rhs
      ∀ g : Graph, Gadget h g →
        g.size=8*((WheelHybrid.wheel (arcs a) π).edges.length*X)+27*E+3*X+1 →
        ∀ out : Tour g, RealThreshold.quality g α out →
        let verdict := decideFrom h g (PromiseNoise.allowance E q) out
        ((∃ v, 160*q*sourceErrors owner rhs v ≤ E) → verdict=true) ∧
        ((∀ v, 80*q*E ≤ 160*q*sourceErrors owner rhs v + E) → verdict=false) := by
  obtain ⟨p,q,hq,pq,frac,rational⟩ := RefinedAssembly.real_guarantee above unit
  refine ⟨q,hq,?_⟩
  intro minimum
  obtain ⟨a,size,_,π,avoid,hw,useTour⟩ :=
    RefinedAssembly.gap_reduction p q hq pq frac (max minimum (480*q))
  have d : (arcs a).marks.card=320*(a+1) := by
    change (marks (rep wheel64 (Amplifier64.periods a+1))).card=320*(a+1)
    rw [(wheel_sizes _).2.2.2]; unfold Amplifier64.periods; omega
  have prec : minimum ≤ 320*(a+1) := (le_max_left ..).trans size
  have room : 480*q ≤ 320*(a+1) := (le_max_right ..).trans size
  refine ⟨a,d ▸ prec,π,avoid,hw,?_⟩
  intro E X positive owner reg rhs
  dsimp only
  intro g gadget cities out quality
  have occ := occurrence_count (arcs a) owner reg
  rw [d] at occ
  have posX : 0<X := by
    by_contra! h
    have zx : X=0 := by omega
    simp [zx] at occ
    omega
  have qbound : 160*q ≤ E := by
    have h := Nat.mul_le_mul_left (320*(a+1)) posX
    have r : 480*q ≤ 3*E := room.trans ((by simpa only [Nat.mul_one] using h : 320*(a+1)≤320*(a+1)*X).trans_eq occ)
    exact Nat.le_of_mul_le_mul_left (show 3*(160*q)≤3*E by simpa only [←Nat.mul_assoc,Nat.reduceMul] using r) (by decide : 0<3)
  obtain ⟨enough,noise,small,big⟩ := PromiseNoise.conditions hq qbound
  obtain ⟨yes,no⟩ := useTour owner reg rhs (PromiseNoise.allowance E q) enough noise g gadget cities
    out (rational g out quality)
  constructor
  · rintro ⟨v,ok⟩
    exact yes ⟨v,small _ ok⟩
  · intro all
    exact no (fun v => big _ (all v))
end MainTheorem
