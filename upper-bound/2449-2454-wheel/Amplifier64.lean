import WheelBudget
import WheelWords
import WheelProofMinimal
import LayerExponent

/-! Combining the low/high estimates for the density-32/5 family. Minimising
a cut can change the number of selected checkers. Each restricted regime is
counted in its own layer, and only the union over all layers covers every cut. -/
set_option maxRecDepth 1200
set_option maxHeartbeats 300000
namespace Amplifier64
open Filter Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofPeriod
open WheelProofExistence WheelProofMinimal WheelLimits WheelWords TinyCuts

theorem contained {I : Type*} [Fintype I] [DecidableEq I] {n j : ℕ} (a : Arcs I n) (b : Bool) :
    restricted a j b ⊆ failingPerms (j := j) a := by
  classical
  intro π h
  obtain ⟨s,c,w,_⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,s,c,mem_powerset.mpr w.1,w.2.1⟩

def periods (k : ℕ) := 64*k+63
def half (k : ℕ) := 864*(k+1)

noncomputable def labels (k : ℕ) :
    Fin (rep wheel64 (periods k+1)).length ≃ Slots (half k) := by
  apply Fintype.equivOfCardEq
  simp only [Slots,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,(wheel_sizes _).2.2.1]
  unfold periods half
  omega

theorem tiny_layer {a n j : ℕ} (e : Fin (rep wheel64 (a+1)).length ≃ Slots n)
    (tiny : 10000*j ≤ 2*n) :
    ((failingPerms (j := j) (cycleArcs e (marks (rep wheel64 (a+1))))).card : ℝ) /
        Fintype.card (Equiv.Perm (Slots n)) ≤ 4*small (2*n) j := by
  by_cases zero : j=0
  · subst j; simp [zero_failures,small,WheelLimits.raw]
  have sz := Fintype.card_congr e
  simp only [Fintype.card_fin,Slots,Fintype.card_prod,Fintype.card_bool] at sz
  let code (s : Layer (Slots n) j) := word e s.val
  have inj : Function.Injective code := (word_injective e).comp Subtype.val_injective
  have b := checker_frequency (cycleArcs e (marks (rep wheel64 (a+1)))) code inj (by
    intro s
    obtain ⟨l,o,d,t⟩ := geometry64 a e s.val
    have c := (mem_powersetCard.mp s.property).2
    exact ⟨l.trans (by omega),o.trans c,d,by simpa [c,start] using t⟩) (Nat.pos_of_ne_zero zero) tiny
  rw [frequency_count] at b
  simpa [small,tiny,WheelLimits.raw,Nat.cast_mul,mul_assoc] using b

theorem positive (a : ℕ) : 0 < (rep wheel64 (a+1)).length-1 := by
  rw [(wheel_sizes _).2.2.1]
  omega

def Good (a : ℕ) : Prop :=
    let e := labels a
    let marks' := marks (rep wheel64 (periods a+1))
    ∃ π : Equiv.Perm (Slots (half a)),
      (∀ i ∉ marks', permute π (checkerEdge (m := (rep wheel64 (periods a+1)).length-1) e (positive _) i) ∉ slotPairs (half a)) ∧
      HybridRounding.Expands (WheelHybrid.wheel (cycleArcs e marks') π)

def LargeBound (ρ : ℝ) : Prop :=
  ∀ (a j : ℕ) (hi : Bool), let n := half a
    let marks' := marks (rep wheel64 (periods a+1))
    let A := cycleArcs (labels a) marks'
    LayerExponent.rate j (2*n) ∈ Set.Icc (1/10000:ℝ) (1/2) →
    ((restricted A j hi).card:ℝ)/Fintype.card (Equiv.Perm (Slots n)) ≤ 2*((2*n:ℕ)+1:ℝ)*ρ^(2*n)

theorem from_large {ρ : ℝ} (hρ : 0<ρ) (ρ1 : ρ<1) (large : LargeBound ρ) :
    ∀ᶠ a : ℕ in atTop, Good a := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_below hρ.le ρ1 (by norm_num : (0:ℝ)<1/80))
  apply eventually_atTop.mpr
  refine ⟨M,?_⟩
  intro a ha
  let n := half a
  let m := 2*n
  let pat := rep wheel64 (periods a+1)
  let e := labels a
  let A := cycleArcs e (marks pat)
  let P := Fintype.card (Equiv.Perm (Slots n))
  let B (j : ℕ) := (restricted A j true).card + (restricted A j false).card
  have len : pat.length=m := by
    change (rep wheel64 (periods a+1)).length=2*n
    rw [(wheel_sizes _).2.2.1]; dsimp only [n,periods,half]; omega
  have d : (marks pat).card=320*(a+1) := by
    change (marks (rep wheel64 (periods a+1))).card=320*(a+1)
    rw [(wheel_sizes _).2.2.2]; unfold periods; omega
  have hP : 0<(P:ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : 0<n := by dsimp only [n,periods,half]; omega
  have est (j : ℕ) (hj : j≤n) : (B j:ℝ)/P ≤ 8*small m j+4*((m:ℝ)+1)*ρ^m := by
    have sp : 0≤small m j := WheelBudget.small_nonneg _ _
    have lp : 0≤((m:ℝ)+1)*ρ^m := mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (pow_nonneg hρ.le _)
    have add : (B j:ℝ)/P = ((restricted A j true).card:ℝ)/P + ((restricted A j false).card:ℝ)/P := by
      simp [B,add_div]
    rw [add]
    by_cases ht : 10000*j ≤ m
    · have single (hi : Bool) : ((restricted A j hi).card:ℝ)/P ≤ 4*small m j := by
        have f := tiny_layer e ht
        apply le_trans _ f
        apply div_le_div_of_nonneg_right _ hP.le
        exact_mod_cast Finset.card_le_card (contained A hi)
      linarith [single true, single false]
    · have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by dsimp [m]; omega)
      have z : (m:ℝ)<10000*(j:ℝ) := by exact_mod_cast Nat.lt_of_not_ge ht
      have z' : 2*(j:ℝ) ≤ m := by exact_mod_cast (show 2*j≤m by dsimp [m]; omega)
      have rg : LayerExponent.rate j m ∈ Set.Icc (1/10000:ℝ) (1/2) := by
        exact ⟨(le_div_iff₀ mp).mpr (by linarith),(div_le_iff₀ mp).mpr (by linarith)⟩
      have single (hi : Bool) : ((restricted A j hi).card:ℝ)/P ≤ 2*((m:ℝ)+1)*ρ^m := large a j hi rg
      linarith [single true, single false]
  have t := WheelBudget.fraction_sum hρ.le ρ1 (hM m (by dsimp only [m,n,half]; omega)) n P B est hP hn rfl
  have budget := WheelBudget.budget_of_fraction hn (d := (marks pat).card) (by rw [d]; dsimp only [n,periods,half]; omega)
    (by rw [d]; dsimp only [n,periods,half]; omega) t
  obtain ⟨π,avoid,expands⟩ := exists_restricted (m := pat.length-1) e (by dsimp only [m,n,half] at len; omega)
    (marks pat) (by
      have sz : pat.length-1+1=2*n := by change pat.length-1+1=m; dsimp only [m] at len ⊢; omega
      have eq := congrArg (fun t => (t-(marks pat).card)*(P*n)) sz
      dsimp only at eq
      rw [eq]
      exact budget)
  refine ⟨π,avoid,WheelHybrid.satisfies _ _ ?_⟩
  intro j s bad
  obtain ⟨c,hc,hbad⟩ := bad
  exact (not_lt_of_ge (expands j s c (mem_powerset.mp hc))) hbad
end Amplifier64
