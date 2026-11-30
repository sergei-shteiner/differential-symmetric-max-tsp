import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! Eliminate the integer error allowance from the XOR promise. A PCP gap
with the fixed rational error 1/(160q) supplies an integer satisfying every
premise of the regular-source threshold theorem. -/
namespace PromiseNoise

def allowance (E q : ℕ) := E / (80*q)

theorem budget {q E : ℕ} (hq : 0 < q) (large : 160*q≤E) :
    80*(q*allowance E q) ≤ E ∧ E≤160*q*allowance E q := by
  let D := 80*q
  have hd : 0 < D := by dsimp [D]; omega
  have hqp : 1 ≤ E/D := (Nat.le_div_iff_mul_le hd).mpr (by dsimp [D]; omega)
  have rem := Nat.mod_lt E hd
  have eq := Nat.mod_add_div E D
  have lb := Nat.mul_le_mul_left D hqp
  have lo := Nat.div_mul_le_self E D
  change 80*(q*(E/D))≤E ∧ E≤160*q*(E/D)
  change E%D + D*(E/D)=E at eq
  have u : E ≤ 2*D*(E/D) := by nlinarith
  dsimp [D] at eq u ⊢
  constructor
  · simpa only [D,Nat.mul_comm (E/(80*q)),Nat.mul_assoc] using lo
  · simpa only [← Nat.mul_assoc, Nat.reduceMul] using u

theorem conditions {q E : ℕ} (hq : 0 < q) (large : 160*q≤E) :
    let e := allowance E q
    40*q≤E ∧ 80*(q*e)≤E ∧
    (∀ u : ℕ, 160*q*u≤E → u≤e) ∧
    (∀ u : ℕ, 80*q*E≤160*q*u+E → E≤2*u+2*e) := by
  obtain ⟨lo,hi⟩ := budget hq large
  have hpos : 0<160*q := by omega
  have hpos' : 0<80*q := by omega
  refine ⟨by omega,lo,?_,?_⟩
  · intro u hu
    exact Nat.le_of_mul_le_mul_left (hu.trans hi) hpos
  · intro u hu
    have h : 80*q*E≤80*q*(2*u+2*allowance E q) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h hpos'
end PromiseNoise
