import Mathlib.Logic.Function.Iterate
import Lean.Elab.Tactic.Omega

/-! A bound on the number of applications of a deterministic transition.
The bound is external to the transition. A caller must supply a concrete
step function and exhibit a trace to the specified result. -/
namespace OperationalTrace

def Within {σ : Type*} (step : σ → σ) (a b : σ) (budget : Nat) : Prop :=
  ∃ k ≤ budget, step^[k] a = b

namespace Within
variable {σ : Type*} {step : σ → σ} {a b c : σ} {u v w : Nat}

theorem refl (a : σ) : Within step a a 0 := ⟨0, Nat.le_refl _, rfl⟩
theorem single (a : σ) : Within step a (step a) 1 := ⟨1, Nat.le_refl _, rfl⟩

theorem mono (h : Within step a b u) (uv : u ≤ v) : Within step a b v := by
  obtain ⟨k, hk, out⟩ := h
  exact ⟨k, Nat.le_trans hk uv, out⟩

theorem seq (h : Within step a b u) (g : Within step b c v) : Within step a c (u+v) := by
  obtain ⟨i, hi, ei⟩ := h
  obtain ⟨j, hj, ej⟩ := g
  exact ⟨j+i, by omega, by rw [Function.iterate_add_apply,ei,ej]⟩

theorem enter (h : Within step (step a) b u) : Within step a b (u+1) :=
  (single a |>.seq h).mono (by omega)

theorem one {a b : σ} (h : step a = b) : Within step a b 1 :=
  h ▸ single a

theorem zero_iff {a b : σ} : Within step a b 0 ↔ a=b := by
  constructor
  · rintro ⟨k,hk,h⟩
    have : k=0 := by omega
    subst k; exact h
  · rintro rfl; exact refl a

/-- Embed a submachine in a caller. The caller must implement every
nonstationary transition. It can dispatch immediately at a stationary
return state, since waiting there cannot change the submachine result. -/
theorem lift {τ : Type*} {outer : τ → τ} (wrap : σ → τ)
    (agree : ∀ s, outer (wrap s) = wrap (step s) ∨ step s = s)
    (trace : Within step a b u) : Within outer (wrap a) (wrap b) u := by
  obtain ⟨k, hk, done⟩ := trace
  apply Within.mono (u := k) _ hk
  induction k generalizing a with
  | zero =>
    change a = b at done
    subst b; exact refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at done
    rcases agree a with sim | fixed
    · exact ((one sim).seq (ih (a := step a) (by omega) done)).mono (by omega)
    · rw [fixed] at done
      exact (ih (a := a) (by omega) done).mono (by omega)

end Within
end OperationalTrace
