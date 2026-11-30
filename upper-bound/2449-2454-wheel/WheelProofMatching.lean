import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Data.NNRat.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Exact double counting for a labelled random perfect matching. A uniform
permutation of the `2n` checker labels is applied before grouping them into
`n` disjoint pairs. Sums encode expectations without division or rounding. -/
namespace WheelProofMatching
open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Layer (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :=
  ↥((univ : Finset α).powersetCard k)

def permute {k : ℕ} (π : Equiv.Perm α) (s : Layer α k) : Layer α k :=
  ⟨s.1.map π.toEmbedding, mem_powersetCard.mpr
    ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp s.2).2⟩⟩

theorem permute_trans {k : ℕ} (π σ : Equiv.Perm α) (s : Layer α k) :
    permute σ (permute π s) = permute (π.trans σ) s := by
  apply Subtype.ext
  exact map_map _ _ _

def permuteEquiv {k : ℕ} (π : Equiv.Perm α) : Layer α k ≃ Layer α k where
  toFun := permute π
  invFun := permute π.symm
  left_inv s := by rw [permute_trans]; apply Subtype.ext; simp [permute]
  right_inv s := by rw [permute_trans]; apply Subtype.ext; simp [permute]

/-- Every equal-sized pair of subsets lies in the same orbit: independently
match chosen and unchosen checker labels and paste the two bijections. -/
theorem transitive {k : ℕ} (s t : Layer α k) : ∃ π : Equiv.Perm α, permute π s = t := by
  classical
  let p := fun a : α => a ∈ s.1
  let q := fun a : α => a ∈ t.1
  have pc : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by
    simpa [p, q] using (mem_powersetCard.mp s.2).2.trans (mem_powersetCard.mp t.2).2.symm
  let a := Fintype.equivOfCardEq pc
  let b := Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl p q pc)
  let π := ((Equiv.sumCompl p).symm.trans (a.sumCongr b)).trans (Equiv.sumCompl q)
  refine ⟨π, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    have hpx : p x := hx
    change q (π x)
    simp only [π, Equiv.trans_apply, Equiv.sumCompl_apply_symm_of_pos p x hpx,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (a ⟨x, hpx⟩).property
  · simp only [permute, card_map]
    exact le_of_eq ((mem_powersetCard.mp t.2).2.trans (mem_powersetCard.mp s.2).2.symm)

/-- The image of a fixed `k`-set under a uniform permutation is uniform
among all `k`-sets. This identity works for every nonnegative rational-valued test. -/
theorem uniform_layer {k : ℕ} (s : Layer α k) (f : Layer α k → ℚ≥0) :
    (Fintype.card α).choose k * (∑ π : Equiv.Perm α, f (permute π s)) =
      Fintype.card (Equiv.Perm α) * ∑ t : Layer α k, f t := by
  classical
  have same (t : Layer α k) :
      (∑ π : Equiv.Perm α, f (permute π t)) = ∑ π : Equiv.Perm α, f (permute π s) := by
    obtain ⟨σ, rfl⟩ := transitive s t
    let e' : Equiv.Perm α ≃ Equiv.Perm α := σ.symm.equivCongr (Equiv.refl α)
    refine Fintype.sum_equiv e' _ _ (fun π => ?_)
    rw [permute_trans]
    rfl
  have card : Fintype.card (Layer α k) = (Fintype.card α).choose k := by
    simp [Layer]
  calc
    _ = ∑ t : Layer α k, ∑ π : Equiv.Perm α, f (permute π t) := by
      simp_rw [same]; simp [card, nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm α, ∑ t : Layer α k, f (permute π t) := Finset.sum_comm
    _ = _ := by
      have h (π : Equiv.Perm α) : (∑ t : Layer α k, f (permute π t)) = ∑ t, f t :=
        (permuteEquiv π).sum_comp f
      simp_rw [h]; simp [nsmul_eq_mul]

abbrev Slots (n : ℕ) := Fin n × Bool

def pairLabels (n : ℕ) : Finset (Slots n) ≃ (Fin n → Bool × Bool) where
  toFun s i := (decide ((i, false) ∈ s), decide ((i, true) ∈ s))
  invFun f := univ.filter (fun (i,b) => if b then (f i).2 else (f i).1)
  left_inv s := by ext ⟨i,b⟩; cases b <;> simp
  right_inv f := by funext i; apply Prod.ext <;> simp

def ones (b : Bool) : ℕ := if b then 1 else 0

def selected (p : Bool × Bool) := ones p.1 + ones p.2
def cross (p : Bool × Bool) : ℕ := if p.1 = p.2 then 0 else 1

def crosses {n : ℕ} (s : Finset (Slots n)) := ∑ i, cross (pairLabels n s i)

theorem selected_card {n : ℕ} (s : Finset (Slots n)) :
    ∑ i, selected (pairLabels n s i) = s.card := by
  have h : (∑ p : Slots n, (if p ∈ s then 1 else 0 : ℕ)) = s.card := by simp
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  simpa [selected, pairLabels, ones, add_comm] using h

/-- Single matching edge with marked cut `s`: `y` counts selected endpoints
and `u` counts a crossing. Summing its four colourings gives a quadratic. -/
def atom (u y : ℚ≥0) (p : Bool × Bool) := u ^ cross p * y ^ selected p

theorem quadratic (u y : ℚ≥0) : ∑ p, atom u y p = 1 + 2*u*y + y^2 := by
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool, atom, cross, selected, ones]
  ring

theorem matching_sum (n : ℕ) (u y : ℚ≥0) :
    (∑ s : Finset (Slots n), u ^ crosses s * y ^ s.card) = (1 + 2*u*y + y^2)^n := by
  calc
    _ = ∑ f : Fin n → Bool × Bool, ∏ i, atom u y (f i) := by
      refine Fintype.sum_equiv (pairLabels n) _ _ (fun s => ?_)
      simp [atom, prod_mul_distrib, prod_pow_eq_pow_sum, crosses, selected_card]
    _ = (∑ p, atom u y p)^n := (Fintype.sum_pow (atom u y) n).symm
    _ = _ := by rw [quadratic]

/-- Cross-multiplied probability-generating-function bound for the matching:
the left side sums over every actual permutation of pairs of slots. -/
theorem matching_moment {n k : ℕ} (s : Layer (Slots n) k) (u y : ℚ≥0) :
    ((2*n).choose k : ℚ≥0) * y^k *
      (∑ π : Equiv.Perm (Slots n), u ^ crosses (permute π s).1) ≤
      Fintype.card (Equiv.Perm (Slots n)) * (1 + 2*u*y + y^2)^n := by
  classical
  have h := uniform_layer s (fun t => u ^ crosses t.1 * y^k)
  have kcard (t : Layer (Slots n) k) : t.1.card = k := (mem_powersetCard.mp t.2).2
  have hc : Fintype.card (Slots n) = 2*n := by simp [Slots, Nat.mul_comm]
  rw [hc] at h
  have layerBound : (∑ t : Layer (Slots n) k, u ^ crosses t.1 * y ^ k) ≤
      (1 + 2*u*y + y^2)^n := by
    rw [← matching_sum]
    calc
      _ = ∑ t : Layer (Slots n) k, u ^ crosses t.1 * y ^ t.1.card :=
        Finset.sum_congr rfl (fun t _ => by rw [kcard t])
      _ ≤ _ := by
        rw [Finset.sum_coe_sort ((univ : Finset (Slots n)).powersetCard k)
          (fun t => u ^ crosses t * y ^ t.card)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le _)
  calc
    _ = Fintype.card (Equiv.Perm (Slots n)) * ∑ t : Layer (Slots n) k, u ^ crosses t.1 * y^k := by
      rw [← h, ← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_left' layerBound _

/-- Pairing the checker slots defines a simple perfect matching before it is
joined to the circle. Two checkers conflict with the circle precisely when
some forbidden two-set is sent onto one of these pairs. -/
def slotPair {n : ℕ} (i : Fin n) : Layer (Slots n) 2 :=
  ⟨{(i,false), (i,true)}, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩⟩

theorem slotPair_injective (n : ℕ) : Function.Injective (@slotPair n) := by
  intro i j h
  have hi : (i, false) ∈ (slotPair i).1 := by simp [slotPair]
  rw [h] at hi
  simpa [slotPair] using hi

def slotPairs (n : ℕ) := (Finset.univ : Finset (Fin n)).image slotPair

theorem slotPairs_card (n : ℕ) : (slotPairs n).card = n := by
  simp [slotPairs, Finset.card_image_of_injective _ (slotPair_injective n)]

/-- `Pr[π sends a fixed edge onto a matching pair] = n/binom(2n,2)`.
This is an exact equality for every labelled two-set. -/
theorem forbidden_edge {n : ℕ} (e : Layer (Slots n) 2) :
    ((2*n).choose 2 : ℚ≥0) *
      (∑ π : Equiv.Perm (Slots n), (if permute π e ∈ slotPairs n then 1 else 0 : ℚ≥0)) =
      Fintype.card (Equiv.Perm (Slots n)) * n := by
  have h := uniform_layer e (fun t => if t ∈ slotPairs n then (1 : ℚ≥0) else 0)
  have cnt {X : Type} [Fintype X] [DecidableEq X] (p : Finset X) :
      (∑ x : X, (if x ∈ p then 1 else 0 : ℚ≥0)) = p.card := by simp
  rw [cnt, slotPairs_card] at h
  have hc : Fintype.card (Slots n) = 2*n := by simp [Slots, Nat.mul_comm]
  simpa only [hc] using h

/-- Finite union estimate, simultaneously for all samples. -/
theorem indicator_union {E X : Type*} [Fintype X] (events : Finset E)
    (hits : X → E → Prop) [∀ x e, Decidable (hits x e)] [DecidableEq E] :
    (∑ x : X, (if ∃ e ∈ events, hits x e then 1 else 0 : ℚ≥0)) ≤
      ∑ e ∈ events, ∑ x : X, (if hits x e then 1 else 0 : ℚ≥0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases h : ∃ e ∈ events, hits x e
  · obtain ⟨e,he,hmatch⟩ := h
    have h' : ∃ y ∈ events, hits x y := ⟨e,he,hmatch⟩
    rw [if_pos h']
    let g := fun e => (if hits x e then 1 else 0 : ℚ≥0)
    have sub := Finset.single_le_sum (f := g) (fun j (_ : j ∈ events) => zero_le _) he
    simpa only [g, if_pos hmatch] using sub
  · rw [if_neg h]; exact zero_le _

/-- A fraction at least `1 − |forbidden|*n/binom(2n,2)` is simple. -/
theorem forbidden_union {n : ℕ} (forbidden : Finset (Layer (Slots n) 2)) :
    ((2*n).choose 2 : ℚ≥0) *
      (∑ π : Equiv.Perm (Slots n),
        (if ∃ e ∈ forbidden, permute π e ∈ slotPairs n then 1 else 0 : ℚ≥0)) ≤
      forbidden.card * (Fintype.card (Equiv.Perm (Slots n)) * n) := by
  classical
  have hu := indicator_union forbidden (fun π e => permute π e ∈ slotPairs n)
  calc
    _ ≤ ((2*n).choose 2 : ℚ≥0) * ∑ e ∈ forbidden, ∑ π : Equiv.Perm (Slots n),
            (if permute π e ∈ slotPairs n then 1 else 0 : ℚ≥0) := mul_le_mul_left' hu _
    _ = _ := by
      rw [Finset.mul_sum]
      simp_rw [forbidden_edge]
      simp [nsmul_eq_mul]

end WheelProofMatching
