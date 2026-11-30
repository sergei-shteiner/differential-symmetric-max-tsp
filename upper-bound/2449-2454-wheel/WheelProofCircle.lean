import WheelProofCuts
import Mathlib.Algebra.BigOperators.Fin

/-! Connect ordinary checker subsets on the labelled cycle to the transfer
matrix trace. `Fin m` indexes the destination of each arc. The source of
arc zero is the final checker, and every other source is its predecessor. -/
namespace WheelProofCircle
open Finset WheelProofMatching WheelProofCuts
open scoped BigOperators

abbrev Mat := Bool → Bool → ℚ≥0

def before : {m : ℕ} → Bool → (Fin m → Bool) → (Fin m → Bool)
  | 0, _, _ => Fin.elim0
  | m+1, s, f => Fin.cons s (fun i : Fin m => f i.castSucc)

def lastBit : {m : ℕ} → Bool → (Fin m → Bool) → Bool
  | 0, s, _ => s
  | m+1, _, f => f (Fin.last m)

theorem before_cons {m : ℕ} (s c : Bool) (f : Fin m → Bool) (i : Fin m) :
    before s (Fin.cons c f) i.succ = before c f i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl

theorem last_cons {m : ℕ} (s c : Bool) (f : Fin m → Bool) :
    lastBit s (Fin.cons c f) = lastBit c f := by
  cases m <;> rfl

def chain {m : ℕ} (A : Fin m → Mat) (s d : Bool) (f : Fin m → Bool) :=
  (∏ i : Fin m, A i (before s f i) (f i)) * (if lastBit s f = d then 1 else 0)

theorem chain_cons {m : ℕ} (A : Fin (m+1) → Mat) (s d c : Bool) (f : Fin m → Bool) :
    chain A s d (Fin.cons c f) = A 0 s c * chain (fun i => A i.succ) c d f := by
  rw [chain, Fin.prod_univ_succ, chain, last_cons]
  simp only [before_cons, Fin.cons_succ, Fin.cons_zero, mul_assoc]
  rfl

def matProduct : {m : ℕ} → (Fin m → Mat) → Mat
  | 0, _ => fun i j => if i = j then 1 else 0
  | _+1, A => fun i j => ∑ b : Bool, A 0 i b * matProduct (fun l => A l.succ) b j

theorem path_sum {m : ℕ} (A : Fin m → Mat) (s d : Bool) :
    ∑ f : Fin m → Bool, chain A s d f = matProduct A s d := by
  induction m generalizing s d with
  | zero => simp [chain, lastBit, matProduct]
  | succ m ih =>
    calc
      _ = ∑ p : Bool × (Fin m → Bool), chain A s d (Fin.cons p.1 p.2) :=
        (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp _ |>.symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [chain_cons, ← Finset.mul_sum, ih, matProduct]

def prev {m : ℕ} : Fin (m+1) → Fin (m+1) := Fin.cons (Fin.last m) Fin.castSucc

theorem before_wrap {m : ℕ} (f : Fin (m+1) → Bool) (i : Fin (m+1)) :
    before (f (Fin.last m)) f i = f (prev i) := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- The complete trace sums each circular bit labelling exactly once. -/
theorem circle_sum {m : ℕ} (A : Fin (m+1) → Mat) :
    (∑ f : Fin (m+1) → Bool, ∏ i, A i (f (prev i)) (f i)) =
    ∑ b : Bool, matProduct A b b := by
  simp_rw [← path_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun f _ => ?_)
  have h : ∀ b : Bool, chain A b b f =
      if f (Fin.last m) = b then ∏ i, A i (f (prev i)) (f i) else 0 := by
    intro b
    by_cases hb : f (Fin.last m) = b
    · subst b; simp [chain, lastBit, before_wrap]
    · simp [chain, lastBit, hb]
  simp_rw [h]
  simp

def cycleArcs {m n : ℕ} (e : Fin (m+1) ≃ Slots n) (marks : Finset (Fin (m+1))) :
    Arcs (Fin (m+1)) n := ⟨fun i => e (prev i), e, marks⟩

def labelling {m n : ℕ} (e : Fin m ≃ Slots n) : Finset (Slots n) ≃ (Fin m → Bool) where
  toFun s i := decide (e i ∈ s)
  invFun f := univ.filter (fun x => f (e.symm x))
  left_inv s := by ext; simp
  right_inv f := by funext; simp

theorem label_card {m n : ℕ} (e : Fin m ≃ Slots n) (s : Finset (Slots n)) :
    ∑ i, bit (labelling e s i) = s.card := by
  calc
    _ = ∑ x : Slots n, (if x ∈ s then 1 else 0 : ℕ) := by
      refine Fintype.sum_equiv e _ _ (fun i => ?_)
      simp [labelling, bit]
    _ = _ := by simp

def entry (t z : ℚ≥0) (D k : ℕ) (mark x y : Bool) :=
  t ^ arcBest D k mark x y * z ^ bit y

/-- Entries use the rational base `t`, cost tilt `t^D` and contact tilt
`k/D`. The entire marked matrix has been multiplied by `t^k`. -/
theorem entry_exponents (D k : ℕ) (hk : k ≤ D) (x y : Bool) :
    arcBest D k false x y = (if x = y then 0 else D) ∧
    arcBest D k true x y = (if x = y then (if y then 0 else k) else D) := by
  cases x <;> cases y <;> simp [arcBest, arcExp, arcCut, edgeCut]
  omega

theorem all_graph_colours {m n : ℕ} (e : Fin (m+1) ≃ Slots n) (marks : Finset (Fin (m+1)))
    (t z : ℚ≥0) (D k : ℕ) :
    (∑ s : Finset (Slots n), t ^ bestExp (cycleArcs e marks) D k s * z ^ s.card) =
      ∑ b : Bool, matProduct (fun i => entry t z D k (decide (i ∈ marks))) b b := by
  rw [← circle_sum]
  refine Fintype.sum_equiv (labelling e) _ _ (fun s => ?_)
  simp only [entry, prod_mul_distrib, prod_pow_eq_pow_sum, label_card]
  rfl

/-- Binding the finite probability inequality to the actual trace with
checker-count tilt `z`. It applies to any placement of an even number of
contacts around the checker circle. -/
theorem circle_cut_bound {m n j D k q : ℕ} (e : Fin (m+1) ≃ Slots n)
    (marks : Finset (Fin (m+1))) (hd : marks.card = 2*q) (hk : k ≤ D)
    (t y z : ℚ≥0) (ht : t ≤ 1) :
    z^j * (((2*n).choose j : ℚ≥0) * y^j * t^((D+k)*q) *
      (failingPerms (j := j) (cycleArcs e marks)).card) ≤
    (Fintype.card (Equiv.Perm (Slots n)) * (1 + 2*t^D*y + y^2)^n) *
      ∑ b : Bool, matProduct (fun i => entry t z D k (decide (i ∈ marks))) b b := by
  let a := cycleArcs e marks
  have h := cut_bound (j := j) a hd hk t y ht
  have h' := mul_le_mul_left' h (z^j)
  let f (s : Finset (Slots n)) := t ^ bestExp a D k s * z ^ s.card
  have tilt : z^j * (∑ s : Layer (Slots n) j, t ^ bestExp a D k s.1) ≤
      ∑ b : Bool, matProduct (fun i => entry t z D k (decide (i ∈ marks))) b b := by
    rw [← all_graph_colours e marks]
    calc
      _ = ∑ s : Layer (Slots n) j, f s.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [f, (mem_powersetCard.mp s.2).2, mul_comm]
      _ ≤ _ := by
        rw [Finset.sum_coe_sort ((univ : Finset (Slots n)).powersetCard j) f]
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => zero_le _)
  rw [mul_left_comm (z^j) (Fintype.card (Equiv.Perm (Slots n)) * (1 + 2*t^D*y + y^2)^n)] at h'
  exact h'.trans (mul_le_mul_left' tilt _)

end WheelProofCircle
