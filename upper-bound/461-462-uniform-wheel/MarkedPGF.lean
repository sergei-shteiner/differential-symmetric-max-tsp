import LocalCut
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MarkedPGF
open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

private theorem marked_expansion (K X : Finset α) (t : ℝ) :
    t^(K ∩ X).card = ∑ H ∈ K.powerset,
      if Disjoint H X then (1-t)^H.card * t^(K \ H).card else 0 := by
  classical
  have unit : ∀ i : α, (if i ∈ X then t else 1) = (if i ∈ X then 0 else 1-t) + t := by
    intro i
    split_ifs <;> ring
  have prodH (H : Finset α) :
      (∏ i ∈ H, (if i ∈ X then 0 else 1-t)) = if Disjoint H X then (1-t)^H.card else 0 := by
    split_ifs with h
    · calc
        _ = ∏ _i ∈ H, (1-t) := prod_congr rfl fun i hi => if_neg (disjoint_left.mp h hi)
        _ = _ := prod_const _
    · obtain ⟨i,hi,hx⟩ := not_disjoint_iff.mp h
      exact prod_eq_zero hi (if_pos hx)
  calc
    _ = ∏ i ∈ K, (if i ∈ X then t else 1) := by
      rw [←prod_filter, filter_mem_eq_inter, prod_const]
    _ = ∑ H ∈ K.powerset, (∏ i ∈ H, if i ∈ X then 0 else 1-t) * ∏ _i ∈ K \ H, t := by
      simp_rw [unit]
      exact prod_add _ _ _
    _ = _ := by
      apply sum_congr rfl
      intro H _
      rw [prodH, prod_const]
      split_ifs <;> simp

private theorem count_disjoint (U H : Finset α) (b : ℕ) (z : ℝ) (sub : H ⊆ U) :
    (∑ X ∈ U.powersetCard b, if Disjoint H X then z else 0) =
      ((U.card-H.card).choose b : ℝ)*z := by
  classical
  have eq : (U.powersetCard b).filter (Disjoint H) = (U \ H).powersetCard b := by
    ext X
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    rw [disjoint_comm (a:=H) (b:=X)]
    tauto
  rw [←sum_filter, eq, sum_const, card_powersetCard, card_sdiff sub, nsmul_eq_mul]

/-- One uniform b-element subset of the available slots. Taking U = L \ J
is conditioning on avoiding J. The displayed sum is over every sample
point with its actual intersection size, not a binomial independence model. -/
theorem conditional_pgf (U K : Finset α) (b : ℕ) (sub : K ⊆ U)
    (pop : 0 < U.card) (size : b ≤ U.card) (t : ℝ) (ht : 0 ≤ t) (t1 : t ≤ 1) :
    (∑ X ∈ U.powersetCard b, t^(K ∩ X).card) / (U.card.choose b : ℝ) ≤
       (1-(1-t)*(b:ℝ)/U.card)^K.card := by
  classical
  let p : ℝ := ((U.card:ℝ)-b)/U.card
  have positive : (0:ℝ) < U.card := by exact_mod_cast pop
  have den : (0:ℝ) < U.card.choose b := by exact_mod_cast Nat.choose_pos size
  have marginal (H : Finset α) (hu : H ⊆ U) :
      ((U.card-H.card).choose b : ℝ) ≤ (U.card.choose b : ℝ) * p^H.card := by
    have le := LocalCut.avoid_many U.card b H.card (card_le_card hu)
    have realLe : (((U.card-H.card).choose b : ℕ):ℝ) * (U.card:ℝ)^H.card ≤
        (U.card.choose b : ℝ) * (((U.card-b:ℕ):ℝ))^H.card := by exact_mod_cast le
    dsimp [p]
    rw [div_pow, ←mul_div_assoc, le_div_iff₀ (pow_pos positive _), ←Nat.cast_sub size]
    exact realLe
  have base : (1-t)*p+t = 1-(1-t)*(b:ℝ)/U.card := by
    dsimp [p]
    field_simp
    ring
  rw [div_le_iff₀ den, ←base, mul_comm]
  simp_rw [marked_expansion K _ t]
  rw [sum_comm]
  calc
    _ = ∑ H ∈ K.powerset, ((U.card-H.card).choose b : ℝ) * ((1-t)^H.card*t^(K \ H).card) := by
      apply sum_congr rfl
      intro H hh
      exact count_disjoint U H b _ (Subset.trans (mem_powerset.mp hh) sub)
    _ ≤ ∑ H ∈ K.powerset, ((U.card.choose b : ℝ)*p^H.card) * ((1-t)^H.card*t^(K \ H).card) := by
      apply sum_le_sum
      intro H hh
      exact mul_le_mul_of_nonneg_right (marginal H (Subset.trans (mem_powerset.mp hh) sub))
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr t1) _) (pow_nonneg ht _))
    _ = (U.card.choose b : ℝ) * ((1-t)*p+t)^K.card := by
      rw [←prod_const (s:=K) ((1-t)*p+t), prod_add (fun _ : α => (1-t)*p) (fun _ => t), mul_sum]
      apply sum_congr rfl
      intro H _
      rw [prod_const, prod_const, mul_pow]
      ring

/-- Explicit conditioning on avoiding all of J in a uniform subset of L.
The denominator counts exactly the remaining equiprobable samples. -/
theorem avoid_then_mark (L J K : Finset α) (b : ℕ) (forbid : J ⊆ L)
    (marks : K ⊆ L \ J) (pop : J.card < L.card) (size : b ≤ L.card - J.card)
    (t : ℝ) (ht : 0 ≤ t) (t1 : t ≤ 1) :
    (∑ X ∈ (L.powersetCard b).filter (Disjoint J), t^(K ∩ X).card) /
        ((L.card-J.card).choose b : ℝ) ≤
      (1-(1-t)*(b:ℝ)/(L.card-J.card:ℕ))^K.card := by
  classical
  have filt : (L.powersetCard b).filter (Disjoint J) = (L \ J).powersetCard b := by
    ext X
    simp only [mem_filter,mem_powersetCard,subset_sdiff]
    rw [disjoint_comm (a:=J) (b:=X)]
    tauto
  have pos : 0 < (L \ J).card := by rw [card_sdiff forbid]; omega
  have count : b ≤ (L \ J).card := by rwa [card_sdiff forbid]
  have h := conditional_pgf (L \ J) K b marks pos count t ht t1
  rwa [filt, ←card_sdiff forbid]

/-- A tunable coefficient bound. It applies to nonnegative t on either
side of 1, without making an independence approximation. -/
theorem coefficient (U K : Finset α) (b : ℕ) (sub : K ⊆ U)
    (y t : ℝ) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    (∑ X ∈ U.powersetCard b, t^(K ∩ X).card) * y^b ≤
      (1+y*t)^K.card * (1+y)^(U \ K).card := by
  classical
  let f := fun i : α => (if i ∈ K then t else 1) * y
  have nonneg (i : α) : 0 ≤ f i := by
    dsimp [f]
    split_ifs <;> nlinarith [mul_nonneg ht hy]
  have one (X : Finset α) : (∏ i ∈ X, f i) = t^(K ∩ X).card * y^X.card := by
    dsimp [f]
    rw [prod_mul_distrib, ←prod_filter, filter_mem_eq_inter, inter_comm X K, prod_const, prod_const]
  have eq : (∑ X ∈ U.powerset, ∏ i ∈ X, f i) = ∏ i ∈ U, (f i + 1) := by
    rw [prod_add f (fun _ => 1)]
    simp
  calc
    _ = ∑ X ∈ U.powersetCard b, ∏ i ∈ X, f i := by
      rw [sum_mul]
      exact sum_congr rfl (fun X hx => by rw [one, (mem_powersetCard.mp hx).2])
    _ ≤ ∑ X ∈ U.powerset, ∏ i ∈ X, f i :=
      sum_le_sum_of_subset_of_nonneg
        (fun X hx => mem_powerset.mpr (mem_powersetCard.mp hx).1)
        (fun X _ _ => prod_nonneg (fun i _ => nonneg i))
    _ = _ := by
      rw [eq, ←prod_sdiff (f:=fun i => f i+1) sub, mul_comm]
      congr 1
      · rw [←prod_const (s:=K) (1+y*t)]
        exact prod_congr rfl (fun i hi => by simp [f, hi]; ring)
      · rw [←prod_const (s:=U \ K) (1+y)]
        exact prod_congr rfl (fun i hi => by simp [f,(mem_sdiff.mp hi).2]; ring)

end MarkedPGF
