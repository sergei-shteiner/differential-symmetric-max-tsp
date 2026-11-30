import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith

namespace Frame
open Finset
open scoped BigOperators

abbrev Blocks (h : ℕ) := Fin h × Bool
abbrev Cuts (h : ℕ) := Equiv.Perm (Blocks h)

def diff (a b : Bool) : ℕ := if a = b then 0 else 1
def cross {h : ℕ} (π : Cuts h) (i j : Blocks h) := diff (π i).2 (π j).2

theorem row_sum {h : ℕ} (π : Cuts h) (i : Blocks h) :
    (∑ j : Blocks h, cross π i j) = h := by
  rw [show (∑ j : Blocks h, cross π i j) =
      ∑ j : Blocks h, diff (π i).2 j.2 from Equiv.sum_comp π (fun j => diff (π i).2 j.2)]
  rw [Fintype.sum_prod_type]
  cases v : (π i).2 <;> simp [Fintype.sum_bool, diff]

theorem edge_average {h : ℕ} (i j : Blocks h) :
    (2*h-1) * (∑ π : Cuts h, cross π i j) ≤ h * Fintype.card (Cuts h) := by
  classical
  by_cases eq : i = j
  · subst j; simp [cross, diff]
  have same (k : Blocks h) (hk : i ≠ k) :
      (∑ π : Cuts h, cross π i k) = ∑ π : Cuts h, cross π i j := by
    let e := (Equiv.swap j k).symm.equivCongr (Equiv.refl (Blocks h))
    have H := e.sum_comp (fun π : Cuts h => cross π i j)
    simpa [e,cross,Equiv.swap_apply_of_ne_of_ne eq hk] using H
  have pt (k : Blocks h) : (∑ π : Cuts h, cross π i k) =
      if k=i then 0 else ∑ π : Cuts h, cross π i j := by
    split_ifs with heq
    · subst k; simp [cross, diff]
    · exact same k (Ne.symm heq)
  have sum := Finset.sum_comm (s := (univ : Finset (Cuts h)))
    (t := (univ : Finset (Blocks h))) (f := fun π k => cross π i k)
  simp_rw [row_sum] at sum
  have replace : (∑ k : Blocks h, ∑ π : Cuts h, cross π i k) =
      ∑ k : Blocks h, (if k=i then 0 else ∑ π : Cuts h, cross π i j) :=
    Finset.sum_congr rfl (fun k _ => pt k)
  rw [replace] at sum
  have cardB : Fintype.card (Blocks h) = 2*h := by simp [Blocks, Nat.mul_comm]
  simpa [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul,cardB, Nat.mul_comm] using sum.symm.le

/-- The quotient multigraph has one edge per circle-block transition and per
checker matching edge. Loops and multiple edges are allowed. -/
theorem block_budget {h q : ℕ} (inc : Fin q → Blocks h × Blocks h) (L : ℕ)
    (required : ∀ π : Cuts h, h*L ≤ ∑ e, cross π (inc e).1 (inc e).2) (hp : 0<h) :
    (2*h-1)*L ≤ q := by
  classical
  let p := Fintype.card (Cuts h)
  have pos : 0<p := Fintype.card_pos
  have lo := Finset.sum_le_sum (s := (univ : Finset (Cuts h))) (fun π _ => required π)
  rw [Finset.sum_comm] at lo
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  have hi := Finset.sum_le_sum (s := (univ : Finset (Fin q)))
    (fun e _ => edge_average (inc e).1 (inc e).2)
  rw [←Finset.mul_sum] at hi
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
  have all := (Nat.mul_le_mul_left (2*h-1) lo).trans hi
  change (2*h-1)*(p*(h*L)) ≤ q*(h*p) at all
  have cancel : (h*p)*((2*h-1)*L) ≤ (h*p)*q := by
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using all
  exact (Nat.le_of_mul_le_mul_left cancel (Nat.mul_pos hp pos))

theorem base_floor (rho : ℚ) (pos : 1 ≤ rho) :
    (101:ℚ)/102 ≤ 1-1/(2*(36*rho+15)) := by
  have valid : 0 < 2*(36*rho+15) := by linarith
  have goal : 1/(2*(36*rho+15)) ≤ (1:ℚ)/102 :=
    (div_le_iff₀ valid).2 (by linarith)
  linarith

theorem asymptotic_frame (rho : ℚ) (density : 3 ≤ rho) :
    (245:ℚ)/246 ≤ 1-1/(2*(36*rho+15)) := by
  have valid : 0 < 2*(36*rho+15) := by linarith
  have goal : 1/(2*(36*rho+15)) ≤ (1:ℚ)/246 :=
    (div_le_iff₀ valid).2 (by linarith)
  linarith

/-- Weak cut expansion λ loses the same factor in soundness. -/
theorem weak_frame (rho lam : ℚ) (enough : 1+2*lam ≤ rho) (unit : lam≤1) (nonneg : 0≤lam) :
    (245:ℚ)/246 ≤ 1-lam/(2*(36*rho+15)) := by
  have valid : 0 < 2*(36*rho+15) := by linarith
  have gap : lam/(2*(36*rho+15)) ≤ (1:ℚ)/246 :=
    (div_le_iff₀ valid).2 (by linarith)
  linarith

theorem four_ports (k rho lam : ℚ) (ports : 4 ≤ k) (enough : 1+2*lam ≤ rho)
    (unit : lam≤1) (nonneg : 0≤lam) :
    (125:ℚ)/126 ≤ 1-lam/(2*(k*(9*rho+3)/2+3)) := by
  have pos : 0 ≤ 9*rho+3 := by linarith
  have limit := mul_le_mul_of_nonneg_right ports pos
  have valid : 0 < 2*(k*(9*rho+3)/2+3) := by linarith
  have gap : lam/(2*(k*(9*rho+3)/2+3)) ≤ (1:ℚ)/126 :=
    (div_le_iff₀ valid).2 (by linarith)
  linarith

end Frame
