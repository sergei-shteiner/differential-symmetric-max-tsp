import WheelHigh64
import WheelMarkedTrace
import WheelHighEvent
import Amplifier64

/-! Conditional endpoint correlation at a fixed checker set implies the
actual macroscopic expansion estimate for both 32/5 matching regimes. -/
namespace WheelHighFromFixed
noncomputable section
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofMinimal
open WheelProofPeriod WheelProofFlip WheelHighEvent WheelCount64 WheelRows64
open scoped BigOperators Classical

theorem sum_moments {X S : Type*} [Fintype X] [Fintype S] [DecidableEq S]
    (bad : X → S → Prop) (C G : S → ℚ≥0) (W : S → X → ℚ≥0) (D T R : ℚ≥0)
    (hw : ∀ x s, bad x s → T ≤ C s*W s x)
    (hm : ∀ s, D * (∑ x, if bad x s then W s x else 0) ≤ R*G s) :
    D*T * (∑ x : X, if ∃ s, bad x s then (1:ℚ≥0) else 0) ≤
      R * ∑ s, C s * G s := by
  classical
  have uni := indicator_union (univ : Finset S) bad
  simp only [mem_univ,true_and] at uni
  have each (s : S) (x : X) :
      T*(if bad x s then 1 else 0) ≤ C s*(if bad x s then W s x else 0) := by
    by_cases h : bad x s
    · simpa [h] using hw x s h
    · simp [h]
  calc
    _ ≤ D*T * ∑ s : S, ∑ x : X, (if bad x s then 1 else 0 : ℚ≥0) := mul_le_mul_left' uni _
    _ = ∑ s : S, D * ∑ x : X, T*(if bad x s then 1 else 0 : ℚ≥0) := by
      simp_rw [← Finset.mul_sum]; ring
    _ ≤ ∑ s : S, D * ∑ x : X, C s * (if bad x s then W s x else 0) :=
      sum_le_sum fun s _ => mul_le_mul_left' (sum_le_sum fun x _ => each s x) _
    _ = ∑ s : S, C s*(D * ∑ x : X, if bad x s then W s x else 0) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum,mul_left_comm]
    _ ≤ ∑ s : S, C s*(R*G s) := sum_le_sum fun s _ => mul_le_mul_left' (hm s) _
    _ = _ := by rw [Finset.mul_sum]; apply sum_congr rfl; intros; ring

/-- The exact remaining sampled endpoint-correlation inequality for each
individual checker set of the concrete wheel. -/
def Fixed : Prop := ∀ (a n j : ℕ) (e : Fin (wheel a).length ≃ Slots n),
    0 < j → j ≤ n → ∀ (s : Layer (Slots n) j) (u : ℚ≥0),
      (∑ π : Equiv.Perm (Slots n), if allowed (cycleArcs e (marks (wheel a))) s π then
        u^crosses (permute π s).1 else 0) ≤
      (NNRat.divNat 961 1024)^(ordinary (cycleArcs e (marks (wheel a))) s.1).card *
        ∑ π : Equiv.Perm (Slots n), u^crosses (permute π s).1

theorem high_moment (corr : Fixed) : WheelHigh64.HighMoment := by
  intro r hr reg a n j e hj hn
  let A := cycleArcs e (marks (wheel a))
  let C := fun s : Layer (Slots n) j => t r^bestExp A 4 r.k s.1
  let D := ((2*n).choose j:ℚ≥0)*y r^j
  let G := fun s : Layer (Slots n) j => NNRat.divNat 961 1024 ^ (ordinary A s.1).card
  let R := (Fintype.card (Equiv.Perm (Slots n)):ℚ≥0)*(1+2*t r^4*y r+y r^2)^n
  let W := fun (s : Layer (Slots n) j) (π : Equiv.Perm (Slots n)) => (t r^4)^crosses (permute π s).1
  obtain ⟨hk,_,ht,_,_⟩ := WheelRows64.parameters r hr
  have point (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j) (h : allowed A s π) :
      t r ^ ((4+r.k)*halfContacts a) ≤ C s * W s π := by
    obtain ⟨c,w,_⟩ := h
    have hit : badAt A π s := ⟨c,mem_powerset.mpr w.1,w.2.1⟩
    simpa only [C,W,mul_comm] using bad_lower A π s (sizes a).2 hk (t r) ht hit
  have each (s : Layer (Slots n) j) :
      D * (∑ π : Equiv.Perm (Slots n), if allowed A s π then W s π else 0) ≤ R * G s := by
    have f := corr a n j e hj hn s (t r^4)
    have m := matching_moment s (t r^4) (y r)
    calc
      _ ≤ D*(G s * ∑ π : Equiv.Perm (Slots n), W s π) := mul_le_mul_left' f _
      _ = (D* ∑ π : Equiv.Perm (Slots n), W s π)*G s := by ring
      _ ≤ R*G s := mul_le_mul_right' m _
  have bound := sum_moments (fun π s => allowed A s π) C G W D
    (t r^((4+r.k)*halfContacts a)) R point each
  apply WheelMarkedTrace.high_circle_of_sum e (marks (wheel a))
  simpa [B,restricted,allowed,D,R,C,G,A] using bound

/-- From the single conditional correlation to a genuine, simple
expanding wheel for every sufficiently large number of 64-period blocks. -/
theorem eventual_graphs (corr : Fixed) : ∀ᶠ a : ℕ in Filter.atTop, Amplifier64.Good a := by
  obtain ⟨ρ,hρ,hlt,bound⟩ := WheelHigh64.large (high_moment corr)
  apply Amplifier64.from_large hρ hlt
  intro a j mode
  dsimp only
  intro range
  let e := Amplifier64.labels a
  have sz : 2*Amplifier64.half a = checks a := (slot_count (a := a) e).1
  rw [sz] at range
  have h := bound a _ j e mode range
  rw [← sz] at h
  exact h

end
end WheelHighFromFixed
