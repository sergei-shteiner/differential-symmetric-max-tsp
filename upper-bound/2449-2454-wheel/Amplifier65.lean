import WheelBudget
import WheelWords
import LayerExponent

/-! Unconditional existence of the project's density-13/2 simple wheel.
Every sufficiently large number of contacts divisible by four is covered.
No graph, probability, cut-count or certificate hypothesis is assumed. -/
namespace Amplifier65
open Filter Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofPeriod
open WheelProofExistence WheelLimits WheelWords TinyCuts
open scoped Topology

/-- The canonical relabelling between the cycle checkers and the matching slots. -/
noncomputable def labels (a : ℕ) :
    Fin (rep wheel65 ((2*a+1)+1)).length ≃ Slots (11*(a+1)) := by
  apply Fintype.equivOfCardEq
  simp [Slots,(wheel_sizes ((2*a+1)+1)).1]
  omega

theorem small_layer {a n j : ℕ} (e : Fin (rep wheel65 (a+1)).length ≃ Slots n)
    (tiny : 10000*j ≤ 2*n) :
    ((failingPerms (j := j) (cycleArcs e (marks (rep wheel65 (a+1))))).card : ℝ) /
        Fintype.card (Equiv.Perm (Slots n)) ≤ 4*small (2*n) j := by
  by_cases zero : j=0
  · subst j; simp [zero_failures,small,raw]
  have sz := Fintype.card_congr e
  simp only [Fintype.card_fin,Slots,Fintype.card_prod,Fintype.card_bool] at sz
  let code (s : Layer (Slots n) j) := word e s.val
  have inj : Function.Injective code := (word_injective e).comp Subtype.val_injective
  have b := checker_frequency (cycleArcs e (marks (rep wheel65 (a+1)))) code inj (by
    intro s
    obtain ⟨l,o,d,t⟩ := geometry65 a e s.val
    have c := (mem_powersetCard.mp s.property).2
    exact ⟨l.trans (by omega), o.trans c,d,by simpa [c,start] using t⟩) (Nat.pos_of_ne_zero zero) tiny
  rw [frequency_count] at b
  simpa [small,tiny,raw,Nat.cast_mul,mul_assoc] using b

/-- A simple wheel on 22(a+1) checkers with 4(a+1) contacts for every
sufficiently large a. Every matching edge joins distinct checkers. No matching
edge duplicates a cycle edge, and all assignments obey the cut inequality. -/
theorem eventually_simple_expander :
    ∀ᶠ a : ℕ in atTop,
      let e := labels a
      let marks' := marks (rep wheel65 ((2*a+1)+1))
      ∃ π : Equiv.Perm (Slots (11*(a+1))),
        (∀ i ∉ marks', permute π (checkerEdge e (by simp [wheel65,rep,gap]) i) ∉ slotPairs (11*(a+1))) ∧
        HybridRounding.Expands (WheelHybrid.wheel (cycleArcs e marks') π) := by
  obtain ⟨ρ,hρ,ρ1,large⟩ := LayerExponent.uniform_large_layer
  obtain ⟨M,hM⟩ := eventually_atTop.mp (WheelBudget.eventually_wheel hρ.le ρ1)
  apply eventually_atTop.mpr
  refine ⟨M,?_⟩
  intro a ha
  let n := 11*(a+1)
  let b := (2*a+1)+1
  let m := 2*n
  let e := labels a
  let pat := rep wheel65 b
  have card := wheel_sizes b
  have len : pat.length=m := by change (rep wheel65 b).length=2*n; rw [card.1]; dsimp [n,b]; omega
  have ml : M ≤ m := by dsimp [m,n]; omega
  apply hM m ml (pat.length-1) n (by omega) rfl e (by dsimp [m,n] at len; omega) (marks pat)
  · have d := card.2.1; change (marks pat).card=2*b at d; rw [d]; dsimp [m,n,b]; omega
  · intro j hj
    have smallpos : 0≤small m j := by unfold small raw; split <;> positivity
    have largepos : 0 ≤ ((m:ℝ)+1)*ρ^m := by positivity
    by_cases tiny : 10000*j≤m
    · have h := small_layer e tiny
      change _ ≤ 4*small m j at h
      linarith
    · have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by dsimp [m,n]; omega)
      have range : LayerExponent.rate j m ∈ Set.Icc (1/10000:ℝ) (1/2) := by
        refine ⟨(le_div_iff₀ mp).mpr ?_,(div_le_iff₀ mp).mpr ?_⟩
        · have z : (m:ℝ)<10000*(j:ℝ) := by exact_mod_cast Nat.lt_of_not_ge tiny
          linarith
        · have z : 2*(j:ℝ)≤m := by exact_mod_cast (show 2*j≤m by dsimp [m]; omega)
          linarith
      have h := large (2*a+1) n j e range
      change _ ≤ 2*((m:ℝ)+1)*ρ^m at h
      linarith
end Amplifier65
