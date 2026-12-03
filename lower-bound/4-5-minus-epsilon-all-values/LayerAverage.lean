import LayerMatching

/-! Uniform rational expectations on a finite product of independent labels. -/
namespace LayerAverage
open Finset
open scoped BigOperators

def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ := (∑ x, f x) / Fintype.card Ω

theorem congr_avg {Ω : Type*} [Fintype Ω] {f g : Ω → ℚ} (h : ∀ x, f x = g x) :
    avg f = avg g := congrArg avg (funext h)

theorem mono_avg {Ω : Type*} [Fintype Ω] {f g : Ω → ℚ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

@[simp] theorem avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℚ) :
    avg (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_div_cancel_left₀, hn]

theorem avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℚ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

theorem avg_mul {Ω : Type*} [Fintype Ω] (c : ℚ) (f : Ω → ℚ) :
    avg (fun x => c*f x) = c*avg f := by simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum {Ω A : Type*} [Fintype Ω] [Fintype A] (f : A → Ω → ℚ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def setAt (x : V → C) (i : V) (u : C) (k : V) := if k = i then u else x k

private def swapAt (i : V) : ((V → C) × C) ≃ ((V → C) × C) where
  toFun p := (setAt p.1 i p.2, p.1 i)
  invFun p := (setAt p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · funext k; by_cases e : k = i <;> simp [setAt, e]
    · simp [setAt]
  right_inv := by
    rintro ⟨x, t⟩
    apply Prod.ext
    · funext k; by_cases e : k = i <;> simp [setAt, e]
    · simp [setAt]

/-- Pinning one independent label to a specified value multiplies the
expectation of the corresponding event by the number of labels. -/
theorem pin (i : V) (u : C) (f : (V → C) → ℚ) :
    (Fintype.card C : ℚ) * avg (fun x => if x i = u then f x else 0) =
      avg (fun x => f (setAt x i u)) := by
  classical
  let g (p : (V → C) × C) := if p.1 i = u then f p.1 else 0
  have e := (swapAt (C := C) i).sum_comp g
  simp only [Fintype.sum_prod_type, g, swapAt, Equiv.coe_fn_mk, setAt, if_pos rfl,
    sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul] at e
  simpa only [avg, ← mul_div_assoc, mul_sum] using congrArg (· / (Fintype.card (V → C) : ℚ)) e.symm

def centered (i : V) (u : C) (x : V → C) : ℚ :=
  (Fintype.card C : ℚ) * (if x i = u then 1 else 0) - 1

/-- A centered coordinate has zero covariance with every quantity that is
unchanged when this coordinate is reset. -/
theorem centered_orthogonal (i : V) (u : C) (f : (V → C) → ℚ)
    (other : ∀ x, f (setAt x i u) = f x) :
    avg (fun x => centered i u x * f x) = 0 := by
  have key := pin i u f
  simp only [other] at key
  have pw (x : V → C) : centered i u x*f x =
      (Fintype.card C : ℚ)*(if x i = u then f x else 0) + (-1)*f x := by
    by_cases h : x i = u
    · simp [centered, h]; ring
    · simp [centered, h]
  simp only [pw, avg_add, avg_mul, key]
  ring

variable [Nonempty C]

theorem centered_second (i : V) (u : C) :
    avg (fun x => centered i u x * centered i u x) = (Fintype.card C : ℚ)-1 := by
  let l : ℚ := Fintype.card C
  have z := centered_orthogonal i u (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at z
  have pw (x : V → C) : centered i u x * centered i u x =
      (l-2)*centered i u x + (l-1) := by
    by_cases h : x i = u <;> simp [centered, h, l] <;> ring
  simp only [pw, avg_add, avg_mul, avg_const, z, mul_zero, zero_add]

omit [Nonempty C] in
theorem weighted_centered (u : C) (p : V → ℚ) :
    avg (fun x => ∑ k, p k*centered k u x) = 0 := by
  rw [avg_sum]
  apply sum_eq_zero
  intro i _
  have h := centered_orthogonal i u (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at h
  simp only [avg_mul,h,mul_zero]

theorem weighted_variance (u : C) (p : V → ℚ) :
    avg (fun x => (∑ k, p k*centered k u x)^2) =
      ((Fintype.card C : ℚ)-1) * ∑ k, (p k)^2 := by
  let l : ℚ := Fintype.card C
  have cross (i j : V) : avg (fun x => centered i u x * centered j u x) =
      if i = j then l-1 else 0 := by
    by_cases e : i = j
    · subst j; simpa [l] using centered_second i u
    · rw [if_neg e]
      exact centered_orthogonal i u _ (fun x => by simp [centered,setAt,Ne.symm e])
  have pw (x : V → C) : (∑ k, p k * centered k u x)^2 =
      ∑ i, ∑ j, (p i*p j)*(centered i u x*centered j u x) := by
    simp only [pow_two, sum_mul, mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  simp only [pw, avg_sum, avg_mul, cross, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [mul_sum]
  apply sum_congr rfl; intro i _; dsimp [l]; ring

end LayerAverage

#print axioms LayerAverage.pin
#print axioms LayerAverage.weighted_centered
#print axioms LayerAverage.weighted_variance
