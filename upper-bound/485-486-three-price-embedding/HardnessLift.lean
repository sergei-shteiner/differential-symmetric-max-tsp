import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Local obstructions and score-transfer lemmas for the hardness reduction
to complete symmetric graphs on a prescribed three-element palette. -/
namespace TernaryHardness

theorem potential_shift {V : Type*} [Fintype V] (σ : V ≃ V)
    (w : V → V → ℝ) (p : V → ℝ) :
    (∑ i, (w i (σ i) + p i + p (σ i))) = (∑ i, w i (σ i)) + 2 * ∑ i, p i := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, σ.sum_comp p]
  linarith

private def bit (b : Bool) : ℝ := if b then 1 else 0

/-- In a binary graph modulo potentials, all three perfect-matching sums on
a four-set have a common constant term. Three distinct values must form an
arithmetic progression. -/
theorem four_vertices_obstruct (x y z c s : ℝ) (hxy : x<y) (hyz : y<z)
    (neq : 2*y≠x+z)
    (a b d e f g : Bool)
    (first : c+s*(bit a+bit b) = x) (second : c+s*(bit d+bit e) = y)
    (third : c+s*(bit f+bit g) = z) : False := by
  cases a <;> cases b <;> cases d <;> cases e <;> cases f <;> cases g <;>
    norm_num [bit] at first second third <;> apply neq <;> linarith

/-- Adding unit potential on at least one end of every length-three edge
excludes the only triangle inequality violation in a (1,2,3) palette. -/
theorem metric_lift (wij wjk wik pi pj pk : ℕ) (h : wik ≤ 1) :
    1+wik+pi+pk ≤ (1+wij+pi+pj)+(1+wjk+pj+pk) := by omega

/-- Distances between the four groups of the irreducible metric instance. -/
def witness (i j : Fin 4) : ℕ :=
  if i=j then 0
  else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then 1
  else if (i=1 ∧ j=3) ∨ (i=3 ∧ j=1) then 3
  else 2

theorem witness_metric : ∀ i j k : Fin 4, witness i k ≤ witness i j+witness j k := by decide

theorem witness_sums : witness 0 1 + witness 2 3 = 2 ∧
    witness 0 3 + witness 1 2 = 4 ∧ witness 0 2 + witness 1 3 = 5 := by decide

/-- If every transversal quartet is hit and an edit hits at most k² of
them, at least k² edits are needed. -/
theorem edit_count (k e : ℕ) (hk : 0<k) (h : k^4 ≤ e*k^2) : k^2≤e := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<k^2 by positivity)
  simpa [← pow_add] using h

/-- A tour of the changed instance, pulled back with the same cyclic order,
loses at most twice the uniform pointwise perturbation D. -/
theorem perturbation {α M m M' m' A A' D : ℝ} (nonneg : 0≤α) (unit : α≤1)
    (hi : M-D≤M') (lo : m-D≤m') (out : A'-D≤A)
    (solver : α*M'+(1-α)*m'≤A') : α*M+(1-α)*m-2*D≤A := by
  nlinarith [mul_nonneg nonneg (sub_nonneg.mpr hi),
    mul_nonneg (sub_nonneg.mpr unit) (sub_nonneg.mpr lo)]

theorem width_to_loss {α M m A D n : ℝ} (unit : α≤1) (width : M-m≤n)
    (qual : α*M+(1-α)*m-2*D≤A) : M-A≤(1-α)*n+2*D := by
  nlinarith [mul_nonneg (sub_nonneg.mpr unit) (sub_nonneg.mpr width)]

/-- At the new limiting 243 cities per ternary equation the entire decision
margin is positive exactly above 485/486. -/
theorem limiting_gap (α : ℝ) : 243*(1-α)<1/2 ↔ (485:ℝ)/486<α := by
  constructor <;> intro h <;> linarith

/-- The regular-XOR YES score α(N-e) exceeds the NO score N-E/2+e once
finite-size and noise terms fit within the limiting margin. -/
theorem finite_gap {α N E e : ℝ} (budget :
    (1-α)*(N-243*E)+(1+α)*e < (1/2-243*(1-α))*E) :
    N-E/2+e < α*(N-e) := by linarith only [budget]

/-- For α=p/q above the ceiling, the integer margin is at least one.
Here X=E/d, so the first cost bound follows from d≥100q. -/
theorem explicit_gap {p q N E e X : ℝ} (p0 : 0≤p) (q0 : 0<q) (order : p≤q)
    (margin : 1≤486*p-485*q) (e0 : 0≤e) (x0 : 0≤X)
    (cities : N=243*E+9*X+1) (period : 100*q*X≤E)
    (large : 100*q≤E) (noise : 100*q*e≤E) : q*(N-E/2+e)<p*(N-e) := by
  have E0 : 0<E := by linarith
  rw [cities]
  nlinarith only [mul_nonneg E0.le (sub_nonneg.mpr margin), period, large, noise,
    mul_nonneg p0 x0, p0, mul_nonneg (sub_nonneg.mpr order) e0, E0]

end TernaryHardness
