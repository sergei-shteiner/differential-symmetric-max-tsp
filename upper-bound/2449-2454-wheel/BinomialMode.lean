import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WheelBinomial

def term (n a b j : ℕ) := n.choose j * a^j * b^(n-j)

private theorem adjacent {n a b j : ℕ} (hj : j < n) :
    term n a b (j+1) * ((j+1)*b) = term n a b j * ((n-j)*a) := by
  have exp : n-j = (n-(j+1))+1 := by omega
  unfold term
  calc
    _ = (n.choose (j+1)*(j+1)) * a^j * b^(n-j) * a := by
      rw [exp, pow_succ a, pow_succ b]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private theorem inc {n a b j : ℕ} (hn : n=a+b) (hb : 0 < b) (hj : j < a) :
    term n a b j ≤ term n a b (j+1) := by
  have mult : (j+1)*b ≤ (n-j)*a := by
    calc
      _ ≤ a*b := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_comm a b]; exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.mul_le_mul_left (term n a b j) mult
  rw [← adjacent (by omega)] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

private theorem dec {n a b j : ℕ} (hn : n=a+b) (hb : 0 < b) (hja : a ≤ j) (hj : j < n) :
    term n a b (j+1) ≤ term n a b j := by
  have mult : (n-j)*a ≤ (j+1)*b := by
    calc
      _ ≤ b*a := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_comm b a]; exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.mul_le_mul_left (term n a b j) mult
  rw [← adjacent hj] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem modal {a b : ℕ} (hb : 0 < b) (j : ℕ) (hj : j ≤ a+b) :
    term (a+b) a b j ≤ term (a+b) a b a := by
  by_cases hl : j ≤ a
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hl
    have h : ∀ k, j+k ≤ a → term (a+b) a b j ≤ term (a+b) a b (j+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro hk; exact le_trans (ih (by omega)) (inc rfl hb (by omega))
    exact ht ▸ h t (by omega)
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
    have h : ∀ k, a+k ≤ a+b → term (a+b) a b (a+k) ≤ term (a+b) a b a := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        exact le_trans (dec (a := a) (n := a+b) (j := a+k) rfl hb (Nat.le_add_right ..) (by omega)) (ih (by omega))
    rw [ht]
    exact h t (by omega)

/-- The exact, denominator-cleared modal bound
1 ≤ (n+1)*choose(n,a)*(a/n)^a*(1-a/n)^(n-a) with n=a+b. -/
theorem binomial_denominator (a b : ℕ) (hb : 0 < b) :
    (a+b)^(a+b) ≤ ((a+b)+1)*term (a+b) a b a := by
  rw [add_pow]
  calc
    _ ≤ ∑ _j ∈ Finset.range (a+b+1), term (a+b) a b a := by
      apply Finset.sum_le_sum
      intro j hj
      simpa [term, mul_assoc, mul_left_comm, mul_comm] using
        modal hb j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp
end WheelBinomial
