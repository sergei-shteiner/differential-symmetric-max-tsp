import Std

/-!
Numerical reductions for differential approximation of unrestricted symmetric
Max TSP. For a rational ratio p/q we use p and q as uniform integer parameters
independent of the input. All inequalities are cross-multiplied.
This file proves no hardness theorem and assumes no unproved axioms.
-/

namespace GapTransfer

def flip (w : Int) := 3 - w

theorem flip_one_two {w : Int} (h : w = 1 ∨ w = 2) :
    flip w = 1 ∨ flip w = 2 := by unfold flip; omega

theorem flip_tour (edges : List Int) :
    (edges.map flip).sum = 3 * (edges.length : Int) - edges.sum := by
  induction edges with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.ofNat_succ, flip] at *
    omega

theorem same_size_reverses {a b : List Int} (n : a.length = b.length) :
    (a.map flip).sum ≤ (b.map flip).sum ↔ b.sum ≤ a.sum := by
  rw [flip_tour, flip_tour, n]
  omega

/-- If original optima are m and M, flipped optima are C-M and C-m.
The whole range has the same length. -/
theorem diff_flip (p q C m M out : Int) :
    p * ((C - m) - (C - M)) ≤ q * ((C - out) - (C - M)) ↔
      p * (M - m) ≤ q * (M - out) := by
  have a : (C - m) - (C - M) = M - m := by omega
  have b : (C - out) - (C - M) = M - out := by omega
  rw [a, b]

theorem one_two_range (edges : List Int) (weights : ∀ x ∈ edges, x = 1 ∨ x = 2) :
    (edges.length : Int) ≤ edges.sum ∧ edges.sum ≤ 2 * (edges.length : Int) := by
  induction edges with
  | nil => decide
  | cons x xs ih =>
    have hx := weights x (by simp)
    have ht := ih (fun y hy => weights y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Int.ofNat_succ]
    omega

theorem one_two_spread {short long : List Int} (same : short.length = long.length)
    (hs : ∀ x ∈ short, x = 1 ∨ x = 2) (hl : ∀ x ∈ long, x = 1 ∨ x = 2) :
    long.sum ≤ 2 * short.sum := by
  have hs' := (one_two_range short hs).1
  have hl' := (one_two_range long hl).2
  rw [← same] at hl'
  omega

/-- A min-differential p/q guarantee implies the ordinary approximation
ratio (2q-p)/q when M ≤ 2m. -/
theorem standard_from_diff {p q m M out : Int} (hpq : p ≤ q)
    (spread : M ≤ 2 * m) (diff : p * (M - m) ≤ q * (M - out)) :
    q * out ≤ (2 * q - p) * m := by
  have hcap := Int.mul_le_mul_of_nonneg_left spread (show 0 ≤ q - p by omega)
  have hscale : (q - p) * (2 * m) = 2 * (q * m - p * m) := by
    rw [Int.mul_left_comm, Int.sub_mul]
  rw [hscale, Int.sub_mul] at hcap
  rw [Int.mul_sub, Int.mul_sub] at diff
  rw [Int.sub_mul, Int.mul_assoc]
  omega

/-- For any ordinary hardness threshold a/b, the saving below that
threshold is (aq - b(2q-p))/(bq), uniformly over all inputs. -/
theorem any_uniform_saving {a b p q : Int} (hb : 0 < b) (hq : 0 < q)
    (hpq : p ≤ q) (ratio : b * (2 * q - p) < a * q) :
    ∃ gain : Int, 0 < gain ∧ 0 < b * q ∧
      ∀ m M out : Int, M ≤ 2 * m → p * (M - m) ≤ q * (M - out) →
        (b * q) * out ≤ (a * q - gain) * m := by
  refine ⟨a * q - b * (2 * q - p), by omega, Int.mul_pos hb hq, ?_⟩
  intro m M out spread diff
  have h := standard_from_diff hpq spread diff
  have hs := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ b by omega)
  rw [← Int.mul_assoc, ← Int.mul_assoc] at hs
  have gain_eq : b * (2 * q - p) = a * q - (a * q - b * (2 * q - p)) := by omega
  rwa [gain_eq] at hs

/-- Specialization for the earlier 535/534 ordinary hardness threshold. -/
theorem uniform_saving {p q : Int} (hq : 0 < q) (hpq : p ≤ q)
    (ratio : 533 * q < 534 * p) :
    ∃ gain : Int, 0 < gain ∧ 0 < 534 * q ∧
      ∀ m M out : Int, M ≤ 2 * m → p * (M - m) ≤ q * (M - out) →
        (534 * q) * out ≤ (535 * q - gain) * m :=
  any_uniform_saving (by decide) hq hpq (by omega)

/-- Specialization for Liu, Spalding-Jamieson and Zheng (2026), Theorem 1.1.
The differential threshold is 2 - 2639/2634 = 2629/2634. -/
theorem uniform_saving_2026 {p q : Int} (hq : 0 < q) (hpq : p ≤ q)
    (ratio : 2629 * q < 2634 * p) :
    ∃ gain : Int, 0 < gain ∧ 0 < 2634 * q ∧
      ∀ m M out : Int, M ≤ 2 * m → p * (M - m) ≤ q * (M - out) →
        (2634 * q) * out ≤ (2639 * q - gain) * m :=
  any_uniform_saving (by decide) hq hpq (by omega)

private theorem above_three_quarters {p q x y : Int} (hq : 0 < q) (hy : 0 < y)
    (ratio : 3 * q < 4 * p) (diff : p * y ≤ q * x) : 3 * y < 4 * x := by
  have h := Int.mul_lt_mul_of_pos_right ratio hy
  rw [Int.mul_assoc, Int.mul_assoc] at h
  have h' := Int.mul_le_mul_of_nonneg_left diff (by decide : (0 : Int) ≤ 4)
  by_cases conclusion : 3 * y < 4 * x
  · exact conclusion
  · have hle : 4 * x ≤ 3 * y := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hle (show 0 ≤ q by omega)
    rw [Int.mul_left_comm q 4, Int.mul_left_comm q 3] at hm
    omega

/-- A YES instance has maximum ≥ H and minimum ≥ b. With H>b the
separation inequality forces every p/q-differential output strictly above N
whenever p/q > 3/4. Thus NO instances whose maximum is ≤ N can be separated
by comparing one feasible output with N. This proves the numerical separation
condition only, without asserting existence of an NP-hard source family. -/
theorem yes_no_separation {p q b N H m M out : Int}
    (hq : 0 < q) (hpq : p ≤ q) (ratio : 3 * q < 4 * p)
    (range_pos : b < H) (sep : 4 * N ≤ 3 * H + b)
    (yes_min : b ≤ m) (yes_max : H ≤ M)
    (diff : p * (M - m) ≤ q * (out - m)) : N < out := by
  have hp : 0 ≤ p := by omega
  have hH := Int.mul_le_mul_of_nonneg_left yes_max hp
  have hb := Int.mul_le_mul_of_nonneg_left yes_min (show 0 ≤ q - p by omega)
  rw [Int.sub_mul, Int.sub_mul] at hb
  rw [Int.mul_sub, Int.mul_sub] at diff
  have coarse : p * (H - b) ≤ q * (out - b) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have strict := above_three_quarters hq (show 0 < H - b by omega) ratio coarse
  omega

end GapTransfer
